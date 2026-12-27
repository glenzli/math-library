# #h-193847fc172a089b 降秩像和近线性分片

令 $1\le m\le N$，$U\subset\mathbb R^m$ 为开集，$f:U\to\mathbb R^N$ 为 Lipschitz 映射。记 $\mathcal H^m$ 为归一化的 $m$ 维 Hausdorff 测度：先以小直径集合覆盖，按直径的 $m$ 次幂计价，再让最大允许直径趋零；乘一个只依赖 $m$ 的常数，使它在任意 $m$ 维仿射平面上等于通常的 $m$ 维 Lebesgue 测度。这个归一化存在：在 $\mathbb R^m$ 的小立方体上用立方网格给出有限上界，而任意小直径集合可装进同阶体积的小立方体，给出严格正的下界；平移不变、局部有限的 Borel 测度只能是 Lebesgue 测度的常数倍。

命题 #h-ae1b0c5fdd7bd900（归一化 Hausdorff 测度的 Lipschitz 像界）：若 $T$ 在某个集合上是 $M$-Lipschitz，则
$$
                   \mathcal H^m(T(E))\le M^m\mathcal H^m(E).
 \tag{30.1}
$$

命题 #h-c06a01f098470819（正交坐标中的线性面积因子）：令 $A:\mathbb R^m\to\mathbb R^N$ 为线性映射。用 $m$ 维归一化 Hausdorff 测度量像，
$$
 \mathcal H^m(A(E))=J(A)|E|,\qquad
 J(A)=\sqrt{\det(A^\top A)} .
 \tag{30.2}
$$
若 $A$ 单射，在像空间选正交坐标后应用线性换元。若 $A$ 降秩，Gram 因子和像的相应维数测度均为零。

引理 #h-ca95ed5ccd8322fc（降秩像没有 $m$ 维面积）： 设 $C$ 是 $f$ 可微而导数不满列秩的点集。则 $\mathcal H^m(f(C))=0$。

**证明。** 只需考虑 $C$ 的一个有界部分。记 $L$ 为 Lipschitz 常数，固定 $0<\varepsilon<1$ 与小尺度 $\delta>0$。在每个 $x\in C$ 选任意小的 $r<\delta$，使 $B_{5r}(x)\subset U$ 并且
$$
       |f(y)-f(x)-Df(x)(y-x)|\le 5\varepsilon r
          \qquad(y\in B_{5r}(x)).
$$
因为 $\|Df(x)\|\le L$、其秩至多 $m-1$，线性部分落在某个至多 $(m-1)$ 维的半径 $5Lr$ 球内。将该平面球划成尺度 $\varepsilon r$ 的小格，像的整个 $5\varepsilon r$ 邻域可用至多
$C_{m,N}(1+L/\varepsilon)^{m-1}$ 个直径 $C_{m,N}\varepsilon r$ 的球覆盖。因此一只这样的 $B_{5r}(x)$ 的像，在该尺度下所需的总 $m$ 次幂成本至多 $C_{m,N}(1+L)^{m-1}\varepsilon r^m$。

用球的五倍覆盖引理，从这些小球里选可数个互不交的 $B_{r_i}(x_i)$，使五倍球覆盖这个有界点集。由于小球全在某个固定有界集内，$\sum_i r_i^m$ 有统一界。因此所得像覆盖的总成本不超过 $C\varepsilon$，最大直径随 $\delta\downarrow0$ 而趋零，故 $\mathcal H^m(f(C))\le C\varepsilon$。再令 $\varepsilon\downarrow0$。$\square$

这里一个点的导数降秩，只说明其邻域像进入薄带，不能直接断言薄带等于一个零测平面。选取可加成本的覆盖，才把许多不同方向的薄带合在一起。

引理 #h-cdf76ea61a5d3383（近线性的单射片）： 固定 $0<\varepsilon<1$。满列秩的可微点可分为可数个不交的 Borel 片 $E_j$；对每一片存在单射线性映射 $A_j$，使
$$
 |f(y)-f(x)-A_j(y-x)|\le\varepsilon |A_j(y-x)|
                   \qquad(x,y\in E_j).
 \tag{30.3}
$$
在该片上的每个点，对所有向量 $v$ 也有
$|(Df(x)-A_j)v|\le\varepsilon|A_jv|$。

**证明。** 用可数稠密的满秩矩阵覆盖各个 $Df(x)$。对选中的 $A_j$，令 $\sigma_j=\min_{|v|=1}|A_jv|>0$，使 $\|Df(x)-A_j\|<\varepsilon\sigma_j/2$；对每个满秩点总能找到这样的近邻。可微性再给一个半径，在该半径内线性化误差不超过 $\varepsilon\sigma_j|y-x|/2$。按矩阵编号和可用的半径下界 $1/k$ 分组，再以直径小于 $1/k$ 的网格小块切开；同一片中的两点满足所需估计。分组条件可用可数稠密的测试点写出，$Df$ 的条目在可微集可由坐标差商的极限取作 Borel 函数；故各组可选为 Borel。按编号先到先得去重，即成不交分片。$\square$
