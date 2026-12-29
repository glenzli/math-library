# #h-b545f910c5c0559d 唯一静止 boost 与零空间分量

教材来源为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的 `books/mathematical-relativity/01_minkowski_plane_and_lorentz_transformations.md`。沿用 @h-6485816e789a9576 的正双曲正弦矩阵约定。

习题 #h-6e7ba91a5096872a（唯一使空间分量为零的 boost）：设 $v=(t,x)$、$t>|x|$。求使 $B_\eta v$ 的空间分量为零的唯一实参数 $\eta$，并确定此时的时间分量。判断对类空或类光向量能否使空间分量为零。

解答 #h-2045d00d156f8a43（对应 @h-6e7ba91a5096872a）：记 $p=t+x$、$m=t-x$，两数均正。按 @h-c03aa4df7a64da6c，空间分量为零当且仅当 $e^\eta p=e^{-\eta}m$，等价于 $e^{2\eta}=m/p$。实指数在正数上的逆给出唯一值
$$
\eta=\tfrac12\ln\frac{t-x}{t+x}.
$$
此时两个零坐标相等且为正，乘积等于 $q(v)$，故 $B_\eta v=(\sqrt{q(v)},0)$。非零的类空或类光向量满足 $q\le 0$。若其像的空间分量为零，可逆性迫使时间分量非零，像的二次型便严格为正，与二次型保持矛盾。
