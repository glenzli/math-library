# 第二章　同一条波在网格上为何换了速度

把一段正弦场填进周期网格，运行一步后再量它的峰值向前走了多少。不同波长给出的差别在宽间距的网格上最容易辨认。通过把每一步写成复指数的乘法，可以直接量出相位的变化。还可以用同一套分析检查最短周期的模式，知道离散能量虽仍守恒，数据却会在什么步长下逐步变大。

## 2.1 在半点和半时刻分别留下相位

沿用[第一章](01_staggered_energy.md)的更新。令 $k=2\pi m/(Nh)$ 为允许波数，取 $\xi=kh$、$\Omega=\omega\tau$。复平面波在两网格上的取值为
$$
E_j^n=\mathsf E e^{i(j\xi-n\Omega)},\qquad
H_{j+1/2}^{n+1/2}=\mathsf H e^{i((j+1/2)\xi-(n+1/2)\Omega)} .
$$
所有差分算子都是实线性的，使用复数求模态后可以取实部表示实波。空间和时间的半格相位各自来自数据所处的位置。

**命题 2.1（色散关系）。** 设 $\sigma=\tau/h$。非零平面波模式的相位满足
$$
\sin^2(\Omega/2)=\sigma^2\sin^2(\xi/2).
$$
若 $0<\sigma<1$ 且 $0<\xi\le\pi$，向右传播的正频率分支可取 $\Omega=2\arcsin(\sigma\sin(\xi/2))$。

**证明。** 磁场的时间差带因子 $e^{-i\Omega/2}-e^{i\Omega/2}=-2i\sin(\Omega/2)$，电场的空间差带因子 $e^{i\xi/2}-e^{-i\xi/2}=2i\sin(\xi/2)$。在磁场更新中约去公共的相位，得到 $\sin(\Omega/2)\mathsf H=\sigma\sin(\xi/2)\mathsf E$。在电场更新中，$D^*$ 的符号使空间因子为 $-2i\sin(\xi/2)$，因此得到 $\sin(\Omega/2)\mathsf E=\sigma\sin(\xi/2)\mathsf H$。这个二元齐次系统有非零解，当且仅当其行列式为零，于是得到关系式。对所述 $\sigma,\xi$ 取反正弦的主值给出所写的分支。$\square$

例如 $h=1$、$\tau=1/2$、$\xi=\pi$ 时，$\Omega=\pi/3$，所以 $\omega=2\pi/3$，相位速度 $\omega/k=2/3$。连续波动系统的正向相位速度为 $1$。对于 $\xi$ 很小的波则由 Taylor 展开得到
$$
\frac{\omega}{k}=\frac{2\arcsin(\sigma\sin(\xi/2))}{\sigma\xi}
=1-\frac{1-\sigma^2}{24}\xi^2+O(\xi^4).
$$
低频相位速度接近连续处的数值，网格造成的误差随 $\xi$ 的增加而显现。

## 2.2 临界步长看最高频棋盘模式

如果 $N$ 是偶数，取 $E_j^n=a_n(-1)^j$、$H_{j+1/2}^{n-1/2}=b_n(-1)^j$。这同时给出 $DE^n=-(2a_n/h)(-1)^j$ 和 $D^*H^{n+1/2}=-(2b_{n+1}/h)(-1)^j$。所以更新留在这两个振幅之内，且
$$
\begin{pmatrix}a_{n+1}\\ b_{n+1}\end{pmatrix}
=M_\sigma\begin{pmatrix}a_n\\b_n\end{pmatrix},
\qquad
M_\sigma=\begin{pmatrix}1-4\sigma^2&-2\sigma\\2\sigma&1\end{pmatrix}.
$$

**定理 2.2（偶数周期网格的临界反例）。** 若 $\sigma=1$，存在振幅随步数线性增大的初值。若 $\sigma>1$，存在振幅随步数指数增大的初值。

**证明。** 当 $\sigma=1$，令 $N_0=M_1+I=\begin{pmatrix}-2&-2\\2&2\end{pmatrix}$。它非零且 $N_0^2=0$，故 $M_1^n=(-1)^n(I-nN_0)$。选 $N_0(a_0,b_0)^\top\ne0$ 即得到线性增长。若 $\sigma>1$，$M_\sigma$ 的行列式为 $1$，迹 $2-4\sigma^2<-2$。特征方程的两个实根均为负、乘积为 $1$，且互不相等，因此至少一个根的绝对值大于 $1$。沿对应的实特征向量取初值，振幅呈指数增长。$\square$

在临界模式上，正弦关系仍能给出实相位 $\Omega=\pi$，但相位根重合，单一的振荡解不能覆盖全部初值。守恒能量也在这个模式上失去对两振幅范数的严格下界。因此对偶数网格，要得到第一章结论中的统一范数界，可使用严格的步长限制 $\tau<h$。

## 2.3 相位移动和波包传播

把色散分支延拓为连续波数的函数，可以比较相位速度 $\omega/k$ 与用斜率表示的群速度 $v_g=\mathrm d\omega/\mathrm dk$。在 $0<kh<\pi$ 和 $0<\sigma<1$ 时，
$$
v_g=\frac{\cos(kh/2)}{\sqrt{1-\sigma^2\sin^2(kh/2)}}.
$$
由 $\cos^2(kh/2)=1-\sin^2(kh/2)\le 1-\sigma^2\sin^2(kh/2)$，它介于 $0$ 和 $1$ 之间。随波数接近最高频，群速度趋于零；同一个频率处的相位速度仍可为正。两个速度从不同的测量定义得到，逐渐混在一起的邻近频率应使用斜率描述。

## 习题

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 若 $\sigma=1/2$ 且 $\xi=\pi/3$，求正频分支的 $\Omega$，并由两个模态方程求出 $\mathsf H/\mathsf E$。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 取 $\sigma=1$，对 $0<\xi<\pi$ 计算正频分支的相位速度。为何这项计算没有排除偶数网格在临界步长下的增长模式？

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 在临界棋盘模式中取 $(a_0,b_0)=(1,0)$。写出 $(a_n,b_n)$ 的通式，再核对 $n=1$ 的两次更新。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 把棋盘模式代入第一章的 $\mathcal H^n$，写成 $a_n,b_n$ 的二次型。取 $\sigma=1$ 时找到一组非零初始振幅使能量为零，并求其一次更新的结果。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 固定 $0<\sigma<1$。利用群速度公式计算 $\xi\downarrow0$ 与 $\xi\uparrow\pi$ 的极限，并比较 $\xi=\pi$ 时的相位速度是否也为零。

</div>

[本章习题解答](SOLUTIONS.md#第二章)
