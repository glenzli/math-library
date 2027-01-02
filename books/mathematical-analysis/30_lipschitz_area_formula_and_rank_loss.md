# 第三十章　一个面被折起来，面积该怎样数重数

经典多元换元定理通常要求映射单射且导数可逆。对于一般 Lipschitz 映射，定义域维数可以小于目标空间维数，映射可能非单射，导数可能降秩或在例外点不存在。面积公式同时处理面积倍率、原像重数及降秩点集的像。本章借助近线性的单射分片和降秩像的零测性建立该公式。

## 30.1 面积元可以进入维数更高的空间

令 $1\le m\le N$，$U\subset\mathbb R^m$ 为开集，$f:U\to\mathbb R^N$ 为 Lipschitz 映射。记 $\mathcal H^m$ 为归一化的 $m$ 维 Hausdorff 测度：对直径有统一小上界的可数覆盖，取各覆盖集直径的 $m$ 次幂之和的下确界，再令该上界趋于零；乘一个只依赖 $m$ 的常数，使它在任意 $m$ 维仿射平面上等于通常的 $m$ 维 Lebesgue 测度。这个归一化存在：在 $\mathbb R^m$ 的小立方体上用立方网格给出有限上界，而任意小直径集合可装进同阶体积的小立方体，给出正下界；平移不变、局部有限的 Borel 测度只能是 Lebesgue 测度的常数倍。

覆盖的定义立即给出：若 $T$ 在某个集合上是 $M$-Lipschitz，则
$$
                   \mathcal H^m(T(E))\le M^m\mathcal H^m(E).
 \tag{30.1}
$$
特别地，它将原空间中的零测集送到 $m$ 维零测集。另一方面，若线性映射 $A:\mathbb R^m\to\mathbb R^N$ 单射，在像平面上选取正交坐标，普通线性换元给出
$$
 \mathcal H^m(A(E))=J(A)|E|,\qquad
 J(A)=\sqrt{\det(A^\top A)} .
 \tag{30.2}
$$
若 $A$ 降秩，$J(A)=0$；像所在的低维平面的 $m$ 维测度亦为零。由 Rademacher 定理，$Df$ 几乎处处存在。将 $J_f(x)$ 定义为 $J(Df(x))$，并在不可微处规定为零。

## 30.2 降秩的地方不靠单射分块来处理

**引理 30.1（降秩像没有 $m$ 维面积）。** 设 $C$ 是 $f$ 可微而导数不满列秩的点集。则 $\mathcal H^m(f(C))=0$。

**证明。** 只需考虑 $C$ 的一个有界部分。记 $L$ 为 Lipschitz 常数，固定 $0<\varepsilon<1$ 与小尺度 $\delta>0$。在每个 $x\in C$ 选任意小的 $r<\delta$，使 $B_{5r}(x)\subset U$ 并且
$$
       |f(y)-f(x)-Df(x)(y-x)|\le 5\varepsilon r
          \qquad(y\in B_{5r}(x)).
$$
因为 $\|Df(x)\|\le L$、其秩至多 $m-1$，线性部分落在某个至多 $(m-1)$ 维的半径 $5Lr$ 球内。将该平面中的球按尺度 $\varepsilon r$ 的小格，像的整个 $5\varepsilon r$ 邻域可用至多
$C_{m,N}(1+L/\varepsilon)^{m-1}$ 个直径 $C_{m,N}\varepsilon r$ 的球覆盖。因此，每个这样的 $B_{5r}(x)$ 的像，在该尺度下覆盖集直径的 $m$ 次幂之和至多 $C_{m,N}(1+L)^{m-1}\varepsilon r^m$。

用球的五倍覆盖引理，从这些小球里选可数个互不交的 $B_{r_i}(x_i)$，使五倍球覆盖所考察的有界点集。由于小球全在某个固定有界集内，$\sum_i r_i^m$ 有统一界。因此所得像覆盖中的直径 $m$ 次幂之和不超过 $C\varepsilon$，最大直径随 $\delta\downarrow0$ 而趋零，故 $\mathcal H^m(f(C))\le C\varepsilon$。再令 $\varepsilon\downarrow0$。$\square$

导数降秩只保证相应小邻域的像包含在低维平面球的薄邻域内，而不保证该邻域的像本身包含于低维平面。以上证明使用可求和的覆盖估计得到整个降秩点集之像的零测性。

## 30.3 保持满秩的地方分开数，再把各层加起来

**引理 30.2（近线性的单射片）。** 固定 $0<\varepsilon<1$。满列秩的可微点可分为可数个不交的 Borel 片 $E_j$；对每一片存在单射线性映射 $A_j$，使
$$
 |f(y)-f(x)-A_j(y-x)|\le\varepsilon |A_j(y-x)|
                   \qquad(x,y\in E_j).
 \tag{30.3}
$$
在该片上的每个点，对所有向量 $v$ 也有
$|(Df(x)-A_j)v|\le\varepsilon|A_jv|$。

**证明。** 用可数稠密的满秩矩阵覆盖各个 $Df(x)$。对选中的 $A_j$，令 $\sigma_j=\min_{|v|=1}|A_jv|>0$，使 $\|Df(x)-A_j\|<\varepsilon\sigma_j/2$；对每个满秩点总能找到这样的近邻。可微性再给一个半径，在该半径内线性化误差不超过 $\varepsilon\sigma_j|y-x|/2$。按矩阵编号和可用的半径下界 $1/k$ 分组，再以直径小于 $1/k$ 的网格小块切开；同一片中的两点满足所需估计。分组条件可用可数稠密的测试点写出，$Df$ 的条目在可微集可由坐标差商的极限取作 Borel 函数；故各组可选为 Borel。依次从每一片中去除已归入前面分片的点，即得可数互不相交的分片。$\square$

**定理 30.3（Lipschitz 面积公式）。** 对 Borel 集 $E\subset U$，
$$
       \int_E J_f(x)\,dx
        =\int_{\mathbb R^N}
             \#\{x\in E:f(x)=y\}\,d\mathcal H^m(y).
 \tag{30.4}
$$
更一般地，对非负 Borel 权重 $w$，左边改成 $\int_E wJ_f$，右边就改成对每个原像的 $w(x)$ 求和再积分。原像无穷时，和按有限部分和的上确界理解。

**证明。** 不可微点的像由 (30.1) 为零，降秩点的像由引理 30.1 为零；这些点在左侧积分中的贡献亦为零。把余下部分按引理 30.2 处理。设 $F$ 是一个分片与 $E$ 的交集。由 (30.3)，从 $A_j(F)$ 到 $f(F)$ 的映射及其逆分别有 Lipschitz 常数 $1+\varepsilon$ 与 $(1-\varepsilon)^{-1}$，故
$$
 (1-\varepsilon)^m J(A_j)|F|\le
       \mathcal H^m(f(F))\le (1+\varepsilon)^m J(A_j)|F|.
$$
相同的两个因子分别给出 $\int_F J_f$：在每个点用所有向量的长度作二次型比较
$(1-\varepsilon)^2 A_j^\top A_j\preceq Df^\top Df\preceq(1+\varepsilon)^2 A_j^\top A_j$，再取行列式的平方根。对 Borel 集 $F$，像的可测性也可直接由内逼近得出：在原空间中取 $F$ 的可数个紧子集，使剩余部分为零测集，紧集的像紧，剩余的像依 (30.1) 为零。

因为每片上单射，按片对像的测度求和，即得到原像重数的积分。各片误差比较因子最多为 $[(1+\varepsilon)/(1-\varepsilon)]^m$，上下比较后令 $\varepsilon\downarrow0$ 即得等式。对权重，先用集合指示函数、再用有限的非负线性组合与单调收敛，就得到所述推广。$\square$

该面积公式推广了单射的光滑换元公式：$J_f$ 表示从定义域到目标空间的局部 $m$ 维面积倍率，积分中的原像重数记录多次覆盖。更一般的几何测量背景见 [Federer 对曲率测度的原始论文](https://doi.org/10.1090/S0002-9947-1959-0110078-1)。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1** 对 $f(s,t)=(s,t,as+bt)$，求 $J_f$，并求原参数平面上面积为 $A$ 的矩形在该线性映射下的像面积。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2** 取定义在 $(-1,1)\times(0,1)$ 上的映射 $f(x,y)=(|x|,y)$。分别算原定义域的雅可比积分、像面积及重数积分；再用权重 $w(x,y)=x^2+y$ 检查两侧积分。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3** 在矩形 $(0,1)\times(-1,1)$ 上，改用 $f(x,y)=(x,\max(0,y))$。求 $J_f$ 和各处原像重数，并说明为什么底边上的无穷重数并不会令重数积分发散。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4** 取 $f(u,v)=(R\cos u,R\sin u,v)$，其中 $0<u<4\pi,\ 0<v<H,\ R,H>0$。用面积公式求整张圆柱侧面（不含两端）的面积，明确角度接缝的重数。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5** 设 $f:U\to V$ 是两个 $\mathbb R^m$ 开集间的双 Lipschitz 双射。证明对几乎每个 $x\in U$，有 $J_{f^{-1}}(f(x))=1/J_f(x)$。说明为什么不能无视逆映射的零测异常集。

</div>

[本章习题解答](SOLUTIONS.md#第三十章)
