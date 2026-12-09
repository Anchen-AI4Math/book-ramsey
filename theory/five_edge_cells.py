"""Five-edge cells surviving the exhaustive 340-cell exterior graph screen."""
from itertools import product


def five_edge_cells():
    # The first two representatives survived only without a degree-eight vertex.
    # The third survived only when there is one such vertex.
    return ([(graph,[4,0,n,21-n]) for graph,n in product((62,220),(4,6,8,10))]
            + [(31,[4,1,n,20-n]) for n in (4,6,8,10)])
