# 第五十四章　周期矩阵为什么不仅给出一个复环面，还能给出一只具有正曲率的 Theta 线丛

第九章用归一化全纯微分得到具有正定虚部的周期矩阵，第二十、二十一章把除子积分放进 Jacobi 环面。为了从这个环面进一步研究全纯线丛和除子，一个关键工具是 Riemann Theta 级数。它不是环面上的单值全纯函数，而是满足精确准周期关系的全纯截面。这些变换因子还直接给出线丛的一阶 Chern 类及其主极化。

把这个截面沿 Abel–Jacobi 映射拉回曲面，就可以用曲面上的零点解释环面上的零除子。先算拉回后有多少个零点，再跟踪这批零点的 Abel–Jacobi 和。

## 54.1 全纯多变量高斯级数

设 $g\ge1$，$\Omega$ 为复对称 $g\times g$ 矩阵，$Y=\operatorname{Im}\Omega$ 实对称正定。取复向量 $z\in\mathbb C^g$。定义

$$
 \theta(z\mid\Omega)=
 \sum_{n\in\mathbb Z^g}
       \exp(\pi i n^T\Omega n+2\pi i n^Tz).
 \tag{54.1}
$$

在任何紧致 $z$ 集合上，取 $c>0$ 使 $n^TYn\ge c|n|^2$，并取 $A$ 使 $|\operatorname{Im}z|\le A$，项的模长满足

$$
 \left|e^{\pi i n^T\Omega n+2\pi i n^Tz}\right|
    \le e^{-\pi c|n|^2+2\pi A|n|}.
$$

所以级数在紧集正常收敛；对 $z$ 作任何有限阶偏导只出现多项式增长的 $n$ 因子，仍正常收敛。这证明 $\theta$ 全纯，允许逐项微分。若 $\Omega$ 也在虚部正定的对称矩阵域中变化，局部紧集上同样有统一的 $c>0$，从而对对称矩阵独立变量亦可逐项微分。例如当 $j<k$ 时，$\Omega_{jk}$ 表示同时变化 $(j,k),(k,j)$ 两条目，故

$$
 \partial_{z_j}^2\theta=4\pi i\,\partial_{\Omega_{jj}}\theta,\qquad
 \partial_{z_j}\partial_{z_k}\theta
             =2\pi i\,\partial_{\Omega_{jk}}\theta.
 \tag{54.2}
$$

这些 heat equation 型恒等式只来自指数中的二次型，尤其要区分对角矩阵坐标与独立非对角坐标的系数。

## 54.2 准周期性及复环面上的截面

对任意 $m,l\in\mathbb Z^g$，直接使用整数 Fourier 指数及 $n\mapsto n+l$ 重排，得到

$$
 \boxed{\theta(z+m)=\theta(z),\qquad
 \theta(z+\Omega l)
   =e^{-\pi i l^T\Omega l-2\pi i l^Tz}\theta(z).}
 \tag{54.3}
$$

第二式不是普通周期。记环面 $A_\Omega=\mathbb C^g/(\mathbb Z^g+\Omega\mathbb Z^g)$。对格点 $\gamma=m+\Omega l$ 定义因子

$$
 j_\gamma(z)=e^{-\pi i l^T\Omega l-2\pi i l^Tz}.
$$

验证结合关系：对 $\eta=m'+\Omega l'$，$j_\eta(z+\gamma)j_\gamma(z)$ 的指数中有交叉项 $-2\pi i\,l'^T\Omega l$，并多出 $-2\pi i\,l'^Tm$（其指数为一）。利用 $\Omega$ 对称性整理得 $j_{\gamma+\eta}(z)$。因此如下格作用是自洽的：

$$
 (z,w)\longmapsto(z+\gamma,j_\gamma(z)w).
$$

它给出环面上的全纯线丛 $L$，而截面对应全纯函数 $f$ 满足 $f(z+\gamma)=j_\gamma(z)f(z)$。特别地 Theta 是一个非零全纯截面：在其实周期 Fourier 展开中零频系数一，绝不恒零。由于它的准周期因子从不消失，其零点集合则在格平移下不变，下降为环面上的一个有效零除子。

## 54.3 正定周期矩阵给出的 Hermitian 度量

写 $y=\operatorname{Im}z$。定义纤维范数

$$
 \|(z,w)\|^2=\exp(-2\pi y^TY^{-1}y)|w|^2.
 \tag{54.4}
$$

平移 $z\mapsto z+m+\Omega l$ 时，$y\mapsto y+Yl$，而

$$
 |j_\gamma(z)|^2=e^{2\pi l^TYl+4\pi l^Ty}.
$$

同时 (54.4) 的指数变化为 $-4\pi l^Ty-2\pi l^TYl$，恰好抵消，所以这是线丛 $L$ 上良定义的光滑 Hermitian 度量。

用线丛 Chern 曲率的标准公式：在全纯局部标架下，若纤维范数平方权重为 $h(z)$，则代表一阶 Chern 类的实 $(1,1)$ 形式为 $-(i/2\pi)\partial\bar\partial\log h$。这里 $h=e^{-2\pi y^TY^{-1}y}$；于是

$$
 \begin{aligned}
 \partial\bar\partial(y^TY^{-1}y)
    &=\tfrac12\sum_{j,k}(Y^{-1})_{jk}\,dz_j\wedge d\bar z_k,\\
 \boxed{\omega_L=c_1(L,h)
   =\frac i2\sum_{j,k}(Y^{-1})_{jk}\,dz_j\wedge d\bar z_k.}
 \end{aligned}
 \tag{54.5}
$$

因为 $Y^{-1}$ 正定，这个形式是正的，因此该全纯线丛具有正曲率。在此我们使用标准的 Hermitian 线丛 Chern–Weil 公式；这里只计算代表类的显式形式，不需要预先应用复环面嵌入定理。

## 54.4 为什么这是主极化

用格坐标 $z=u+\Omega v$，其中实向量 $u,v$ 按整数格取模。将 $dz=du+\Omega dv$、$d\bar z=du+\bar\Omega dv$ 代入 (54.5)。由于 $Y^{-1}$ 对称，$du\wedge du$ 项为零；由于 $\Omega=X+iY$ 对称，矩阵 $\Omega^TY^{-1}\bar\Omega=XY^{-1}X+Y$ 也是实对称，故 $dv\wedge dv$ 项为零。混合项系数为 $(i/2)Y^{-1}(\bar\Omega-\Omega)=I$，所以

$$
 \boxed{\omega_L=\sum_{j=1}^g du_j\wedge dv_j.}
 \tag{54.6}
$$

对整数格的交替型取基 $(e_1,\ldots,e_g,\Omega e_1,\ldots,\Omega e_g)$，矩阵为

$$
 \begin{pmatrix}0&I_g\\-I_g&0\end{pmatrix}.
 \tag{54.7}
$$

其行列式为一，故整数型是幺模的。这个正整数交替型称主极化；和只能定义实的正 Hermitian 二次型相比，它还保留完整的整数周期数据。并且

$$
 \int_{A_\Omega}\frac{\omega_L^g}{g!}=1
 \tag{54.8}
$$

因为展开后各 $du_j\wedge dv_j$ 仅能出现一次，积分在格坐标单位立方体上为一（按复定向）。这和线丛的最高 Chern 交数为 $g!$ 相符。

## 54.5 一维 Theta 的零点和环面次数

取 $g=1$，写 $\Omega=\tau$，$\operatorname{Im}\tau>0$。计算

$$
 \theta\left(\frac{1+\tau}{2}\,\middle|\,\tau\right)
  =\sum_{n\in\mathbb Z}(-1)^n e^{\pi i\tau(n^2+n)}=0.
 \tag{54.9}
$$

因为 $n$ 与 $-n-1$ 的二次指数相等而符号相反，绝对收敛保证可以这样配对。这一点已经给出一个零点。下面证明每个基本平行四边形内恰有一个零点（计重数）。

由准周期性，Theta 的对数导数 $q(z)=\theta'(z)/\theta(z)$ 在无零处满足 $q(z+1)=q(z)$，$q(z+\tau)=q(z)-2\pi i$。选一个边界不经过零点的基本平行四边形 $P$（零点离散，所以可选这样的平移）。沿其正向边界积分，上下两条对边相减产生 $2\pi i$，左右两条因 $1$-周期相消，故

$$
 \frac1{2\pi i}\oint_{\partial P}q(z)\,dz=1.
$$

由辐角原理，每个格平移意义下的基本域恰有一个零点且为单根。结合 (54.9)，它就是 $\tfrac12(1+\tau)$ 模周期格的像。这个一维结论和 (54.8) 的线丛次数一一致。

## 54.6 沿 Abel–Jacobi 曲线计算零点和它们的和

设 $X$ 是亏格 $g\ge1$ 的紧连通黎曼曲面，取[第九章](09_harmonic_representatives_and_period_matrices.md)的归一全纯微分 $\omega_1,\ldots,\omega_g$，让 $\Omega$ 等于它们的 $b$ 周期矩阵。于是 $A_\Omega$ 就是 Jacobian $J(X)$。固定 $p_0\in X$，记 $\mathcal A=\mathcal A_{p_0}$ 为[第二十章](20_abel_theorem_and_third_kind_periods.md)的 Abel–Jacobi 映射，并按加法把 $\mathcal A$ 用到除子上。记 $\Theta$ 为 $\theta$ 在 $J(X)$ 上的有效零除子，$\operatorname{Supp}(\Theta)$ 为其支撑。

给定 $z\in J(X)$，令 $\iota_z(p)=\mathcal A(p)-z$，把 $\theta$ 拉回为 $\iota_z^*L$ 的全纯截面 $s_z$。选局部积分支和 $z$ 的提升 $\widetilde z$ 后，这个截面写成 $\theta(\widetilde{\mathcal A}(p)-\widetilde z)$。准周期因子从不为零，所以是否恒零以及各点的零阶不依赖这些选择。记
$$
U=\{z\in J(X):s_z\not\equiv0\}.
$$
在某个点的非零取值能保持于参数的小邻域，故 $U$ 是开集。取任意 $\theta(-\widetilde z)\ne0$ 的参数即可在 $p_0$ 处看到 $s_z\ne0$，所以 $U$ 非空。

**命题 54.1（拉回的零点总数与 Abel–Jacobi 和）。** 对每个 $z\in U$，记 $D_z$ 为 $s_z$ 的零除子，则 $\deg D_z=g$。存在与参数 $z$ 无关的 $\kappa\in J(X)$，使得
$$
\mathcal A(D_z)=z-\kappa\qquad(z\in U).
\tag{54.10}
$$
这里把 $\kappa$ 称为 **Riemann 常数**，并以（54.10）固定它的符号。

**证明。** 非零截面的零阶和等于拉回 Chern 形式的积分。可直接在去掉各零点小圆盘的剩余区域上用截面作标架。令 $d^c=(i/4\pi)(\bar\partial-\partial)$，Chern 形式在这个标架中就是 $-dd^c\log\|s_z\|^2$。Stokes 公式把积分变成沿小圆的正向积分。零阶 $m$ 的局部坐标 $\zeta$ 中，$\log\|s_z\|^2=m\log|\zeta|^2$ 加一光滑函数，小圆积分的极限为 $m$。

由（54.5）及 $d\mathcal A=(\omega_1,\ldots,\omega_g)^{\mathsf T}$，再用[第八章的双线性关系](08_riemann_bilinear_relations_and_real_periods.md)，得到
$$
\begin{aligned}
\int_X\omega_j\wedge\overline{\omega_k}
 &=\overline{\Omega}_{jk}-\Omega_{kj}=-2iY_{jk},\\
\deg D_z
 &=\int_X\iota_z^*\omega_L
 =\frac i2\sum_{j,k}(Y^{-1})_{jk}(-2iY_{jk})
 =\operatorname{tr}(Y^{-1}Y)=g .
\end{aligned}
\tag{54.11}
$$

固定一个参考参数 $z_*\in U$。用相同的积分支写 $s_z/s_{z_*}$。换支时分子、分母的变换因子之商只依赖周期间隔和两个参数，与 $p$ 无关，故
$$
\eta=d\log(s_z/s_{z_*})
$$
是曲面上的亚纯微分。在各零点处，它有至多简单极点，留数是 $D_z-D_{z_*}$ 的系数。沿 $a_j$ 绕行，按（54.3）局部商乘 $1$。沿 $b_j$ 绕行，局部商乘 $\exp(2\pi i(\widetilde z-\widetilde z_*)_j)$。对避开这些零点的环路积分，取两组整向量 $u,v\in\mathbb Z^g$，便有
$$
\frac1{2\pi i}\left(\int_{a_j}\eta\right)_j=u,\qquad
\frac1{2\pi i}\left(\int_{b_j}\eta\right)_j=\widetilde z-\widetilde z_*+v.
$$
从 $\eta$ 减去 $2\pi i\sum_j u_j\omega_j$ 使 $a$ 周期为零。所得 $b$ 周期向量除以 $2\pi i$，再对周期格取模，就是 $z-z_*$。命题 20.1 说明这正是 $\mathcal A(D_z-D_{z_*})$。取 $\kappa=z_*-\mathcal A(D_{z_*})$ 得到（54.10），也说明结果与参考参数无关。

## 54.7 Theta 的零点对应次数 g−1 的有效除子

把各点的 Abel–Jacobi 像相加，得到
$$
W_{g-1}=\{\mathcal A(E): E\ge0,\ \deg E=g-1\}\subseteq J(X).
$$
当 $g=1$，唯一的次数零有效除子是 $0$，故 $W_0=\{0\}$。一般地 $W_{g-1}$ 是紧空间 $X^{g-1}$ 的连续像，因而闭。

**定理 54.2（Riemann 消失定理）。** 在命题 54.1 的符号约定下，
$$
\operatorname{Supp}(\Theta)=W_{g-1}+\kappa.
\tag{54.12}
$$
而且 Jacobian 上的这个 Theta 零除子不可约且约化。

**证明。** 由（54.1）重排 $n\mapsto-n$ 得 $\theta(-z)=\theta(z)$。如果 $z\in\operatorname{Supp}(\Theta)\cap U$，则 $s_z(p_0)=0$，所以 $D_z-p_0$ 是次数 $g-1$ 的有效除子。由（54.10），
$$
z=\mathcal A(D_z-p_0)+\kappa\in W_{g-1}+\kappa .
$$
为了把这个结论延伸到 $s_z\equiv0$ 的参数，要知道 $U$ 在 $\Theta$ 的每个不可约分支上稠密。这里使用复解析超曲面的不可约分解及恒等原理。分支局部有限，紧致性使全局只有有限个分支。在一个不可约分支的相对开集上消失的全纯截面，在该分支上处处消失。[Lebl，《Tasty Bits of Several Complex Variables》，§6.7](https://math.libretexts.org/Bookshelves/Analysis/Tasty_Bits_of_Several_Complex_Variables_%28Lebl%29/06%3A_Complex_Analytic_Varieties/6.07%3A_Irreducibility_Local_Parametrization_and_Puiseux_Theorem)

若不可约分支 $C$ 上有一块相对开集由恒零参数组成，则对每个 $p\in X$，$\theta(z-\mathcal A(p))$ 在这块开集上为零，因而在所有 $z\in C$ 上为零。于是每个 $C-\mathcal A(p)$ 都是 $\operatorname{Supp}(\Theta)$ 的一个分支，因为它不可约且与超曲面同维。这些平移随 $p$ 连续变化而只取有限个不同的紧集。具体地，以环面上的平移不变距离量度，两份平移的 Hausdorff 距离不超过平移量之差的距离。因此 $X$ 连通迫使分支恒定，在 $p=p_0$ 处是 $C$ 自身。由[定理 21.2](21_jacobi_inversion_and_fibers_of_divisors.md)，任意环面点是 $g$ 个 $\mathcal A(p)$ 之和，故 $C$ 将在所有平移下不变，这与 $C$ 是真超曲面矛盾。于是 $U$ 在每个分支都稠密。由 $W_{g-1}+\kappa$ 的闭性，得到整个 $\operatorname{Supp}(\Theta)$ 的包含。

再证反向包含。先取一个次数 $g-1$ 的有效除子 $E$，满足 $E$ 不含 $p_0$ 且 $\ell(E+p_0)=1$。这样的 $E$ 在有序点组成的 $X^{g-1}$ 中构成稠密集，理由如下。$\ell(p_0)=1$，因为单个简单极点给出的非常数函数次数为一，会把 $X$ 双全纯地映到球面，与 $g\ge1$ 矛盾。由[定理 11.2](11_riemann_roch_by_residue_duality.md)，恰有 $g-1$ 维全纯微分在 $p_0$ 消失。依次在不同于 $p_0$ 和已选点的位置加上独立的消失条件，每次取一个当前剩余的非零微分不消失的点，就得到使 $\ell(K_X-E-p_0)=0$ 的 $g-1$ 个点。这里 $K_X$ 是典范除子。由 Riemann–Roch，$\ell(E+p_0)=1$。相应的微分取值行列式有一处非零，所以它的非零处在连通的 $X^{g-1}$ 中开且稠密。排除与 $p_0$ 重合和点彼此重合的位置仍保留稠密性。$g=1$ 时使用空除子，条件由 $\ell(p_0)=1$ 立即成立。

对上述 $E$ 取 $z=\mathcal A(E)+\kappa$。若 $s_z\equiv0$，当然有 $s_z(p_0)=0$。若 $s_z\not\equiv0$，则由（54.10），$\mathcal A(D_z)=\mathcal A(E+p_0)$。两者次数都是 $g$，Abel 定理给出线性等价。由 $\ell(E+p_0)=1$，同一线性系中唯一的有效除子是 $E+p_0$，所以 $D_z=E+p_0$。仍有 $s_z(p_0)=0$，即 $z\in\operatorname{Supp}(\Theta)$。由上述稠密性和闭性，得出全部 $W_{g-1}+\kappa$ 都包含在 $\operatorname{Supp}(\Theta)$ 中。

最后，由（54.12），连通复流形 $X^{g-1}$ 通过全纯映射 $(p_1,\ldots,p_{g-1})\mapsto\sum_i\mathcal A(p_i)+\kappa$ 映满 $\operatorname{Supp}(\Theta)$。若像有多个分支，各分支的原像便是有限个真闭解析子集，不能覆盖连通复流形。因此像不可约。因为 $U$ 在像中稠密，$U$ 的原像是非空开集，故和满足上段条件的稠密集相交。取交集中的 $E$，则 $p_0$ 在 $D_z=E+p_0$ 中恰出现一次。$\theta$ 沿局部曲线 $\iota_z$ 在 $p_0$ 有简单零点，故它在 $\iota_z(p_0)=-z$ 的一阶微分非零。这给出不可约零除子上的一个单重光滑点，因而它的分支重数为一，零除子约化。

若把基点改为 $q_0$ 并记 $a=\mathcal A_{p_0}(q_0)$，新的点映射为 $\mathcal A_{q_0}(p)=\mathcal A_{p_0}(p)-a$。新基点对应的参数 $z$ 给出原来参数 $z+a$ 的零除子 $D$，且 $\mathcal A_{q_0}(D)=\mathcal A_{p_0}(D)-ga$。由（54.10），$\kappa_{q_0}=\kappa_{p_0}+(g-1)a$，恰好补偿 $W_{g-1}$ 的平移。另一种常用记法写 $W_{g-1}-\mathcal K$，对应此处 $\mathcal K=-\kappa$。[Grava，《Riemann Surfaces》，§5.3，定理 5.17](https://people.sissa.it/~grava/Chapt1_5_2018.pdf#page=109)

## 54.8 何时拉回截面在整条曲面上恒零

**推论 54.3。** 给 $z\in J(X)$，取满足 $\mathcal A(D)=z-\kappa$ 的次数 $g$ 有效除子 $D$，这样的 $D$ 由 Jacobi 反演保证存在。则 $s_z\equiv0$ 当且仅当 $\ell(D)\ge2$。若 $\ell(D)=1$，则 $s_z$ 的零除子就是 $D$。

**证明。** 对任一点 $p$，由 Theta 的偶性和（54.12），$s_z(p)=0$ 等价于 $z-\mathcal A(p)=\mathcal A(E)+\kappa$ 对某个次数 $g-1$ 的有效除子 $E$ 成立。结合 $\mathcal A(D)=z-\kappa$ 和 Abel 定理，这又等价于存在一个形如 $E+p$ 的除子与 $D$ 线性等价。

如果 $\ell(D)\ge2$，在 $p$ 取线丛 $\mathcal O_X(D)$ 的截面值至多给一个线性条件，所以有非零截面在 $p$ 消失。这使 $E+p$ 对每个 $p$ 都存在，故 $s_z\equiv0$。如果 $\ell(D)=1$，则 $D$ 是类中唯一的有效除子，只有在 $p$ 属于 $D$ 的支撑时才有 $s_z(p)=0$。于是 $s_z\not\equiv0$，而（54.10）和 Abel 定理给出 $D_z\sim D$，所以 $D_z=D$，包括各个零阶。

## 习题

<div data-mb-exercise="ch54-ex01">

**练习 54.1。** 用重标格点的方式从 (54.1) 导出两个准周期式 (54.3)，并计算格点 $m+\Omega l$ 的变换因子。

</div>

<div data-mb-exercise="ch54-ex02">

**练习 54.2。** 对 $g=2$，直接逐项微分证明 $\partial_{z_1}\partial_{z_2}\theta=2\pi i\partial_{\Omega_{12}}\theta$，解释因子为何不是 $4\pi i$。

</div>

<div data-mb-exercise="ch54-ex03">

**练习 54.3。** 若 $g=1,\Omega=ib$，$b>0$，将 Chern 形式写成通常实部、虚部坐标的形式，并计算其在基本矩形上的积分。

</div>

<div data-mb-exercise="ch54-ex04">

**练习 54.4。** 对 $g=1$，证明 $\theta((1+\tau)/2)=0$，再通过无零边界的平行四边形上的对数导数积分说明它的零阶恰为一。

</div>

<div data-mb-exercise="ch54-ex05">

**练习 54.5。** 对 $g=2$，用 (54.6) 直接计算 $\omega_L^2$ 的积分，并验证格上的交替型矩阵行列式。

</div>

<div data-mb-exercise="ch54-ex06">

**练习 54.6。** 取 $X=\mathbb C/(\mathbb Z+\tau\mathbb Z)$、$p_0=0$、归一微分 $dw$，记 $\delta=[(1+\tau)/2]$。直接求每个 $s_z$ 的零除子及其 Abel–Jacobi 和，从而核对（54.10）和（54.12）中 $\kappa$ 的取值。

</div>

<div data-mb-exercise="ch54-ex07">

**练习 54.7。** 若 $X$ 的亏格为 $2$，用 Abel 定理和 Riemann–Roch 证明 $\mathcal A:X\to J(X)$ 是嵌入，并由定理 54.2 识别 Theta 的零除子。若 $x:X\to\mathbb P^1$ 是二重覆盖，且 $p_0$ 所在的纤维由两个不同点组成，求一个使 $s_z\equiv0$ 的 $z$。

</div>

<div data-mb-exercise="ch54-ex08">

**练习 54.8。** 取 $\Omega=\operatorname{diag}(\tau_1,\tau_2)$，$\operatorname{Im}\tau_i>0$。由级数分解计算 $\Theta$ 的两个分支，并在其交点写出局部方程的最低次非零项。由此判断零除子是否约化，以及 $\Omega$ 能否是亏格 $2$ 曲面的归一周期矩阵。

</div>

[查看本章题解](SOLUTIONS.md#第五十四章)
