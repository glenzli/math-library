# #h-9705ea51a818c76e 欧氏图形长度与正分隔并集

命题 #h-4914cd155634f156（Lipschitz 图的上下界）：设 $I\subset\mathbb R$ 是非空有界区间，$g:I\to\mathbb R$ 是 $K$-Lipschitz 的。令 $\Gamma=\{(t,g(t)):t\in I\}$，平面取欧氏距离。若 $a=\inf I$、$b=\sup I$，则
$$
b-a\le\mathcal H^1(\Gamma)\le\sqrt{1+K^2}\,(b-a).
$$

**证明。** 参数映射 $F(t)=(t,g(t))$ 满足
$$
\|F(t)-F(u)\|^2=|t-u|^2+|g(t)-g(u)|^2
\le(1+K^2)|t-u|^2.
$$
由命题 3.2 和区间公式（命题 3.3）得到上界。第一坐标投影 $\pi(x,y)=x$ 是 $1$-Lipschitz 的，且 $\pi(\Gamma)=I$。对它用命题 3.2，便得 $\mathcal H^1(I)\le\mathcal H^1(\Gamma)$，即所求下界。

引理 #h-bab3138980cf750c（分开的集合可分别计费）：对同一度量空间中的有限族子集 $A_1,\ldots,A_m$，
$$
\mathcal H^1\left(\bigcup_{j=1}^m A_j\right)
\le\sum_{j=1}^m\mathcal H^1(A_j).
$$
若任意两个非空的 $A_i,A_j$（$i\ne j$）之间的距离 $\inf\{d(x,y):x\in A_i,\ y\in A_j\}$ 都为正，则取等号。

**证明。** 固定尺度 $\delta$，把各集合的覆盖合起来，就得到并集的覆盖。若各自的下确界都有限，可分别选取任意接近下确界的覆盖，得到尺度 $\delta$ 下的上界；若有下确界无穷，上界直接成立。

为证等号，去掉空集；只剩至多一块时无需比较。否则取 $\delta$ 小于所有块间距离。任何直径不超过 $\delta$ 的覆盖集至多碰到一块。把并集的覆盖按它碰到的块分组，每一组都盖住相应的块。故总费用至少为 $\sum_j\mathcal H^1_\delta(A_j)$。取下确界，再令 $\delta\downarrow0$，得到反向不等式；这里求和只有有限项。
