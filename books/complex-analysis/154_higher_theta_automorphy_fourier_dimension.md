# 第一百五十四章 高阶 theta 准周期空间的 Fourier 基与零点计数

本章将上一章的双常乘子条件推广至含自变量 $z$ 的指数因子的 theta 型准周期条件。我们构造任意整数阶数相应整函数空间的 Fourier 级数表示，证明正阶空间的维数公式、零阶和负阶分类及每基本域的零点计数，为除子重构和插值理论建立基础。

## 154.1 自守条件与 Fourier 系数递推

固定 $\tau\in\mathbb C$、$\operatorname{Im}\tau>0$，周期格 $\Lambda=\mathbb Z+\tau\mathbb Z$。对整数 $m$ 与两个非零复常数 $\mu_1,\mu_2$，定义整函数向量空间

$$
\mathcal V_m(\mu_1,\mu_2)=
\left\{f:
\begin{array}{l}
f(z+1)=\mu_1 f(z),\\
f(z+\tau)=\mu_2 e^{-\pi i m\tau-2\pi i m z}f(z)
\end{array}
\quad \forall z\in\mathbb C\right\}.
$$

两个格平移必须可交换。比较先平移 $1$ 再平移 $\tau$ 与相反次序的乘子，两者只相差因子 $e^{-2\pi i m}$。整数条件保证相容；若允许 $m$ 为任意复数且要求存在不恒为零的函数，则必有 $e^{-2\pi i m}=1$，即 $m\in\mathbb Z$。

选择 $a$ 使 $e^a=\mu_1$，令 $g(z)=e^{-az}f(z)$、$\kappa=\mu_2 e^{-a\tau}$，化为

$$
g(z+1)=g(z),\qquad
g(z+\tau)=\kappa e^{-\pi i m\tau-2\pi i m z}g(z).
$$

$g$ 为周期整函数，按第150章在每个有限水平带上有正规收敛的 Laurent–Fourier 展开 $g(z)=\sum_{k\in\mathbb Z}c_k e^{2\pi i k z}$。第二个准周期条件的系数比较给

$$
c_k e^{2\pi i k\tau}=\kappa e^{-\pi i m\tau}c_{k+m},
\quad\text{即}\quad
c_{k+m}=\kappa^{-1}e^{\pi i\tau(m+2k)}c_k.
$$

该递推是高阶 theta 空间的基本系数关系。不同于单周期有限指数型函数，正阶 theta 函数一般具有无限频谱，但每个同余类中的 Fourier 系数均由一个初始系数确定。

系数比较所用的逐项平移在每个紧集上合法：若 $z$ 位于紧集，则 $z+\tau$ 也位于另一个紧集；由周期整函数的 Laurent–Fourier 正规收敛性，两侧级数均可进行变量代入。又将右侧乘上 $e^{-2\pi i m z}$ 时，因 $m$ 为整数，频率仅平移整数步，不改变索引集合。最后由 Laurent 系数唯一性逐项比较。

## 154.2 正阶空间的维数

**定理。** 若 $m$ 为正整数，$\mathcal V_m(\mu_1,\mu_2)$ 的复维数为 $m$，一组基可取

$$
f_r(z)=e^{az}\sum_{k\in\mathbb Z}
\kappa^{-k} e^{\pi i\tau(mk^2+2rk)}e^{2\pi i(r+mk)z},
\qquad r=0,\ldots,m-1.
$$

**证明。** 由递推，固定余数 $r\in\{0,\ldots,m-1\}$，对任意 $k\in\mathbb Z$ 有

$$
c_{r+mk}=c_r\kappa^{-k} e^{\pi i\tau(mk^2+2rk)}.
$$

对 $k\ge0$，由向前递推公式反复代入得到；对负整数采用逆向递推。故全部 Fourier 系数由 $m$ 个初始系数唯一确定，空间维数至多为 $m$。反之，对每个余数 $r$，将对应初始系数取为一、其余取为零，得到定理中的级数。对位于固定紧集的 $z$，两侧无穷级数的各项模长均受

$$
C\exp[-\pi m(\operatorname{Im}\tau)k^2+C'|k|]
$$

估计，其中 $C,C'$ 依赖于所给紧集及 $\kappa,a,\tau,r$，而不依赖于 $k$。该 Gaussian 型主控级数可求和，故所得级数正规收敛并定义整函数。逐项平移与整数重编号可验证两个准周期条件；第二个条件亦可由系数递推与 Fourier 展开唯一性得到。不同 $r$ 的频率支集位于互不相交的模 $m$ 同余类中，故这些 $m$ 个函数线性无关。证毕。

当 $\mu_1=\mu_2=1$ 时，取 $a=0,\kappa=1$，即恢复标准高阶 theta 基。由于二次指数衰减控制常乘子引起的线性指数增长，空间维数与常乘子的模无关，始终为阶数 $m$。

若在 Fourier 表达中改变 $a$ 的对数分支，$g$ 被乘上 $e^{-2\pi inz}$，相当于移位并重新编号频率类；维数以及定义的函数空间不受基的选择影响。

特别地，沿逆递推方向，令 $q=r-mn$，从 $c_q=\kappa^{-1}e^{\pi i\tau(2q-m)}c_{q-m}$ 得
$$
c_{r-m(n+1)}=\kappa e^{\pi i\tau(m(2n+1)-2r)}c_{r-mn}.
$$
若闭式在 $k=-n$ 时成立，将其代入即得在 $k=-(n+1)$ 时成立。由 $n=0$ 起归纳，保证负方向的闭式与正方向一致。

## 154.3 每基本域的零点计数

取非零 $f\in\mathcal V_m(\mu_1,\mu_2)$，其对数导数 $\ell=f'/f$ 亚纯，且

$$
\ell(z+1)=\ell(z),\qquad
\ell(z+\tau)=\ell(z)-2\pi i m .
$$

选择边界不经过零点的基本平行四边形 $Q$（零点离散且模格零点类至多有限，故可适当平移）。按逆时针方向积分。沿 $\tau$ 方向的两条相对边由 $1$ 周期性使积分相互抵消；沿 $1$ 方向的下边与上边积分之和为

$$
\int_{z_*}^{z_*+1}(\ell(z)-\ell(z+\tau))\,dz=2\pi i m .
$$

于是

$$
\frac1{2\pi i}\int_{\partial Q}\frac{f'}f\,dz=m.
$$

因函数为整函数，没有极点，由辩值原理知每基本域内计重零点数恰为 $m$。计数与非零常乘子的选择无关：常乘子在对数求导后消除，依赖自变量的指数因子则给出上述整数量。

因此 $m<0$ 时不存在非零整函数，因为零点数不能为负，维数为零。$m=0$ 时无零点，且退化为上一章双常乘子的情况：$f=C e^{az}$，同时需要 $e^a=\mu_1,e^{a\tau}=\mu_2$。若这样的 $a$ 存在，由非共线性它唯一（两个选择差值需同时满足 $b\in2\pi i\mathbb Z$、$b\tau\in2\pi i\mathbb Z$，迫使 $b=0$），空间维数为一，否则为零。

若 $m=0$ 且存在共同指数参数，则两个准周期条件的非零整解为 $Ce^{az}$，其系数 $C$ 任意；若不存在共同参数，则空间仅含零函数。若 $m<0$，辩值原理所得计数为负，是对非零整函数的直接矛盾，并不依赖于正阶 Fourier 基的构造。

![图154-1](figures/154_theta_boundary_argument.svg)

图154-1　基本平行四边形的逆时针边界积分。绿色的两条边相差周期 $1$ 且积分方向相反，所以相消；蓝色的下边与上边分别给出 $\ell(z)$ 与 $-\ell(z+\tau)$ 的积分，利用 $\ell(z+\tau)=\ell(z)-2\pi i m$ 得总边界积分为 $2\pi i m$。图示 $\operatorname{Im}\tau>0$ 的一个斜格，未画内部零点位置。

## 154.4 标准一阶 theta 与高阶 theta 的增长

在 $\mu_1=\mu_2=1$、$m=1$ 时可取

$$
\theta(z)=\sum_{k\in\mathbb Z}e^{\pi i\tau k^2+2\pi i k z}.
$$

令 $z_0=(1+\tau)/2$，则第 $k$ 项在该处为 $(-1)^k e^{\pi i\tau k(k+1)}$。将指标 $k$ 与 $-k-1$ 配对，两项指数相同且符号相反，故 $\theta(z_0)=0$。由每个基本域内计重零点数为一，知此零点为简单零点，全部零点为 $z_0+\Lambda$。下一章将用 $\theta$ 重构零点除子。

正阶 theta 的 Fourier 基还给增长阶至多二。对固定 $r$，模长上界可写成

$$
|f_r(z)|\le C e^{|a||z|+2\pi |r||\operatorname{Im}z|}
\sum_{k\in\mathbb Z}e^{-c k^2+C'(1+|\operatorname{Im}z|)|k|}.
$$

利用 $-c k^2+C'Y|k|\le-c k^2/2+(C')^2Y^2/(2c)$，得 $|f_r(z)|\le C_1 e^{C_2(1+|z|^2)}$。所有有限线性组合保留该增长上界。另一方面，非零函数每格胞恰有 $m$ 个计重零点，各格轨道保持重数。将第137章的平移格点计数按这些零点类的重数相加，再积分（原点按积分计数规范处理），得到 $N(r,0;f)=\frac{\pi m}{2\operatorname{Im}\tau}r^2+O(r+\log r)$，首项系数严格为正。由第一基本定理 $N(r,0;f)\le T(r,f)+O(1)$，非零正阶 theta 的增长阶恰为二（这不宣称所有方向上的二次指数型常数相同）。

上述精确零点计数与整函数模的二次上界同时蕴含 Nevanlinna 增长阶为二及通常最大模增长阶为二：对整函数 $f$，有 $T(r,f)=m(r,f)\le\log^+M(r,f)$，所以零点积分计数的正二次首项给最大模对数的二次下界；前述基展开估计则给最大模对数的二次上界。

## 习题

<div data-mb-exercise="ch154-ex01">

从两个平移运算的相容性推导 $m$ 必须为整数（若允许一般复数参数且函数非零）。

</div>

<div data-mb-exercise="ch154-ex02">

对 $m=2,\mu_1=\mu_2=1$，写出两个 Fourier 基级数，验证它们分别具有偶频和奇频支撑，且线性无关。

</div>

<div data-mb-exercise="ch154-ex03">

从系数递推对负 $k$ 的方向推导闭式 $c_{r+mk}$，并说明非零常乘子不会破坏 Gaussian 收敛。

</div>

<div data-mb-exercise="ch154-ex04">

在基本平行四边形上详细核对 $\ell=f'/f$ 的边界积分符号，证明每格胞计重零点数恰为 $m$。

</div>

<div data-mb-exercise="ch154-ex05">

证明标准一阶 theta 函数在 $(1+\tau)/2$ 为零且是简单零点；说明为何不可能在同一格胞再有第二个根。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十四章)
