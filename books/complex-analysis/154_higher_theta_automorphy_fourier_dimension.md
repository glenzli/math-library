# 第一百五十四章 高阶 theta 准周期空间的 Fourier 基与零点度数

上一章研究双周期平移时乘上常数的亚纯函数。Theta 函数的乘子通常还含有变量 $z$ 的指数因子，这个因子恰好允许整函数在每个格胞拥有正数个零点。本章对任意整数阶数建立明确的 Fourier 基、维数公式以及每格胞零点计数，为下一章的插值和除子条件作准备。

## 154.1 自守条件与规范化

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

两个格平移应当交换。由先平移 $1$ 再平移 $\tau$ 与相反顺序比较，只差因子 $e^{-2\pi i m}$。整数性保证相容；若把 $m$ 允许为任意复数并要求非零函数，则必须 $e^{-2\pi i m}=1$，即 $m\in\mathbb Z$。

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

这是高阶 theta 空间的核心递推。与单周期指数型分类的有限频谱不同，这里一般具有无限多个系数，但每个等差频率类的所有系数由一个种子决定。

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

对 $k\ge0$ 由向前逐次乘递推因子得到；对负整数同样用逆递推，因此整个序列由 $m$ 个种子唯一决定，维数至多 $m$。反向，对每个余数 $r$，取相应种子为一、其余为零，得到定理中的级数。若 $z$ 位于固定紧集，双边项绝对值可由

$$
C\exp[-\pi m(\operatorname{Im}\tau)k^2+C'|k|]
$$

控制，其中 $C,C'$ 依赖该紧集与 $\kappa,a,\tau,r$，不依赖 $k$。该 Gaussian 级数可求和，故正规收敛并定义整函数。逐项平移及正确的整数重编号验证两个准周期条件，或通过系数递推和 Fourier 唯一性验证第二个条件。由于不同 $r$ 的系数支撑在互不相交的模 $m$ 整数类上，这 $m$ 个函数线性无关。证毕。

对于 $\mu_1=\mu_2=1$，可取 $a=0,\kappa=1$，这恢复常见的高阶 theta 基。不论常乘子的模是否为一，二次指数衰减都支配线性的乘子因子，所以维数仍恰为阶数 $m$。

若在 Fourier 表达中改变 $a$ 的对数分支，$g$ 被乘上 $e^{-2\pi inz}$，相当于移位并重新编号频率类；维数以及定义的函数空间不受基的选择影响。

## 154.3 每格胞的零点计数

取非零 $f\in\mathcal V_m(\mu_1,\mu_2)$，其对数导数 $\ell=f'/f$ 亚纯，且

$$
\ell(z+1)=\ell(z),\qquad
\ell(z+\tau)=\ell(z)-2\pi i m .
$$

不妨选平移后的基本平行四边形 $Q$，其边界不经过零点（由于零点离散且格类在紧域中有限，能稍作平移避开）。逆时针遍历边界。其中一对沿 $\tau$ 方向的边由于 $1$ 周期积分相消；沿 $1$ 方向的下边与上边积分相减，贡献为

$$
\int_{z_*}^{z_*+1}(\ell(z)-\ell(z+\tau))\,dz=2\pi i m .
$$

于是

$$
\frac1{2\pi i}\int_{\partial Q}\frac{f'}f\,dz=m.
$$

函数整、无极点，辩值原理说明每格胞的计重零点数恰为 $m$。这个结论对任意非零常乘子均相同；乘子的常数部分在对数求导后消除，而变量部分保留阶数的整数增量。

因此 $m<0$ 时不存在非零整函数，因为零点数不能为负，维数为零。$m=0$ 时无零点，且退化为上一章双常乘子的情况：$f=C e^{az}$，同时需要 $e^a=\mu_1,e^{a\tau}=\mu_2$。若这样的 $a$ 存在，由非共线性它唯一（两个选择差值需同时满足 $b\in2\pi i\mathbb Z$、$b\tau\in2\pi i\mathbb Z$，迫使 $b=0$），空间维数为一，否则为零。

## 154.4 一阶 theta 规范及增长

在 $\mu_1=\mu_2=1$、$m=1$ 时可取

$$
\theta(z)=\sum_{k\in\mathbb Z}e^{\pi i\tau k^2+2\pi i k z}.
$$

令 $z_0=(1+\tau)/2$，则第 $k$ 项在该处等于 $(-1)^k e^{\pi i\tau k(k+1)}$。将 $k$ 与 $-k-1$ 配对，指数相同、符号相反，故 $\theta(z_0)=0$。由每格胞计重零点数为一，此零点简单，全部零点恰为 $z_0+\Lambda$。下一章将以 $\theta$ 作为除子重构的基本因子。

正阶 theta 的 Fourier 基还给增长阶至多二。对固定 $r$，模长上界可写成

$$
|f_r(z)|\le C e^{|a||z|+2\pi |r||\operatorname{Im}z|}
\sum_{k\in\mathbb Z}e^{-c k^2+C'(1+|\operatorname{Im}z|)|k|}.
$$

利用 $-c k^2+C'Y|k|\le-c k^2/2+(C')^2Y^2/(2c)$，得 $|f_r(z)|\le C_1 e^{C_2(1+|z|^2)}$。所有有限线性组合保留该增长上界。另一方面每格胞有 $m$ 个计重零点，格点计数给某个固定非零根的格轨道零点数与 $r^2$ 同阶，所以非零函数的积分零点计数 $N(r,0;f)$ 有正二次首项。由第一基本定理 $N(r,0;f)\le T(r,f)+O(1)$，非零正阶 theta 的增长阶恰为二（这不宣称所有方向上的二次指数型常数相同）。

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
