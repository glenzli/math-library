# 第二十七章　随机 Dyck 路径的高度尺度与 theta 分布

在所有同样长的 Dyck 路径中等概率抽一条，最高点往往远低于它理论上能达到的格数。固定很低的屋顶会留下指数少的路径，固定为总长度的一小部分又不太会拦住路径。真正出现非平凡比例的屋顶随半长的平方根增长。上一章的正弦模态可逐个取到这个尺度，再用 Gaussian 的 Fourier 展开把同一分布换成另一种适合高处的级数。

## 27.1　让屋顶随半长的平方根增长

令 $H_n$ 是均匀半长 $n$ 的 Dyck 路径的最高高度。按[第二十六章](26_bounded_dyck_paths_transfer_and_two_walls.md)的记号，
$$
\Pr(H_n\le h)=D_{n,h}/C_n .
$$

**定理 27.1（高度的平方根极限）。** 对每个 $x>0$，有
$$
\lim_{n\to\infty}\Pr(H_n/\sqrt n\le x)
=F(x),\qquad
F(x)=\frac{4\pi^{5/2}}{x^3}
       \sum_{j=1}^\infty j^2\exp\left(-\frac{\pi^2j^2}{x^2}\right).
\tag{27.1}
$$
这里的归一分母是半长的平方根；若改用总步数 $2n$ 的平方根，则右侧应为 $F(\sqrt2 x)$。

**证明。** 令 $h_n=\lfloor x\sqrt n\rfloor$、$M_n=h_n+2$，则 $M_n/\sqrt n\to x$。由 Stirling 公式，$C_n\sim 4^n/(\sqrt\pi\,n^{3/2})$。在（26.2）中把 $j$ 与 $M_n-j$ 配对，它们的平方权相同；中间若有 $j=M_n/2$，其幂在 $n>0$ 时为零。所以
$$
\frac{D_{n,h_n}}{C_n}
=\frac{4^{n+1}}{C_n M_n}
  \sum_{1\le j<M_n/2}
  \sin^2\left(\frac{\pi j}{M_n}\right)
  \cos^{2n}\left(\frac{\pi j}{M_n}\right).
$$
对固定 $j$，正弦渐近于其自变量；在小角处 $\log\cos u=-u^2/2+O(u^4)$，所以余弦幂趋近 $\exp(-\pi^2 j^2/x^2)$。系数极限正是（27.1）的对应项。

还能控制所有 $j$ 一起取极限。对于 $0\le u<\pi/2$，$\sin u\le u$ 且 $\log\cos u\le-u^2/2$，后一式从 $\tan u\ge u$ 积分而得。对充分大的 $n$，$x/2\le M_n/\sqrt n\le2x$，于是每个带前置因子的项被常数乘 $j^2\exp(-\pi^2j^2/(4x^2))$ 控制，常数与 $j,n$ 无关。将求和范围外的项补零，支配收敛便给所求。保留的不是一个最低模态：在固定 $x$ 的尺度，往后的每个固定 $j$ 仍有非零极限。

## 27.2　从窄屋顶级数换到高屋顶级数

**命题 27.2（同一分布的第二种级数）。** 对 $x>0$，
$$
F(x)=1+2\sum_{k=1}^\infty (1-2k^2x^2)e^{-k^2x^2}.
\tag{27.2}
$$

**证明。** 设 $\Theta(y)=\sum_{m\in\mathbb Z}e^{-\pi y m^2}$，$y>0$。把函数 $u\mapsto e^{-\pi y u^2}$ 按整数平移求和，所得周期函数的 $k$ 次 Fourier 系数是
$$
\int_{\mathbb R} e^{-\pi y u^2}e^{-2\pi i k u}\,du
=y^{-1/2}e^{-\pi k^2/y}.
$$
第一等来自逐平移换元，绝对收敛允许交换；Gaussian Fourier 积分可对频率求导并按 $u$ 分部积分，得方程 $I'(\xi)=-(2\pi\xi/y)I(\xi)$，在零频用通常的 Gaussian 积分定常数 $I(0)=y^{-1/2}$。这个傅里叶级数绝对收敛，在周期点零求值即得 $\Theta(y)=y^{-1/2}\Theta(1/y)$。各项及其导数在 $y$ 的紧正区间内一致收敛，可逐项求导。取 $y=\pi/x^2$，式（27.1）变成 $-2y^{3/2}\Theta'(y)$。对互换式求导后，
$$
-2y^{3/2}\Theta'(y)=\Theta(1/y)+(2/y)\Theta'(1/y),
$$
逐项展开给（27.2）。

第一式适合 $x$ 小，因为第一模态已经给出
$$
F(x)=\frac{4\pi^{5/2}}{x^3}e^{-\pi^2/x^2}
\left(1+O(e^{-3\pi^2/x^2})\right)\quad(x\downarrow0).
$$
第二式适合 $x$ 大，因第一项给上尾
$$
1-F(x)=(4x^2-2)e^{-x^2}+O(x^2e^{-4x^2})\quad(x\to\infty).
\tag{27.3}
$$
两个余项都可在抽出其首个指数后，用剩下的平方指数级数一致控制，例如 $x\ge1$ 时 $\sum_{k\ge2}k^2 e^{-(k^2-4)x^2}$ 有统一上界。$F$ 在正区间连续，因为任一闭正区间上（27.1）一致收敛；它又是各个有限步分布函数的逐点极限，所以非降。从两个边界展开可知，令 $F(x)=0$（$x\le0$）后，$F$ 是从零到一的连续分布函数。这确立了依分布收敛；要把离散期望也取极限，还需另外控制离散高度的尾部，不能只凭（27.1）。

## 习题

<div data-mb-exercise="ch27-ex01">

用（27.1）估计 $F(1)$。记保留首项的值为 $L$，证明 $L\le F(1)\le L/(1-4e^{-3\pi^2})$。

</div>

<div data-mb-exercise="ch27-ex02">

用（27.2）估计 $1-F(2)$。保留首项并给出一个显式相对误差上界；不要在这个问题上把（27.1）的首项误作上尾。

</div>

<div data-mb-exercise="ch27-ex03">

令 $h_n=\lfloor c n^\alpha\rfloor$，其中 $c>0$、$\alpha\ge0$。分别在 $\alpha<1/2,\ \alpha=1/2,\ \alpha>1/2$ 时求 $\Pr(H_n\le h_n)$ 的极限。

</div>

<div data-mb-exercise="ch27-ex04">

设 $Z$ 服从极限分布 $F$。用（27.2）证明 $\mathbb E Z=\sqrt\pi$。提示：先在 $[a,\infty)$ 上积分，其中 $a>0$，最后让 $a$ 下降到零。

</div>

<div data-mb-exercise="ch27-ex05">

设 $Z$ 同上。对实数 $c$，确定 $\mathbb E e^{cZ^2}$ 有限的精确范围，尤其要检查临界值是否也有限。

</div>
