# #h-1bc4cdb016dde764 一维射影联络的换参

习题 #h-0236d18045b87738（一维射影联络的换参）：**1.2　一维中的换参。** 在实线上，令 $D$ 为平直联络，$\widehat\nabla_{\partial_x}\partial_x=x\partial_x$。沿 $D$ 测地线 $x=t$，求满足 $s(0)=0$、$s'(0)=1$ 的 $\widehat\nabla$ 仿射参数，说明它为何不是原参数的仿射函数。

解答 #h-0b34015747cadfaa（对应 @h-0236d18045b87738）：**1.2　一维中的换参。** 因为在单一基方向有 $A(\partial_x,\partial_x)=2\alpha(\partial_x)\partial_x$，此处 $\alpha=(x/2)\,dx$。沿 $x=t$，换参率满足 $r'/r=t$，故
$$
r(t)=e^{t^2/2},\qquad s(t)=\int_0^t e^{u^2/2}\,du .
$$
任一点 $r>0$，因此它是正向重参数。由于 $r(t)$ 并非常数，$s$ 不是 $t$ 的仿射函数。
