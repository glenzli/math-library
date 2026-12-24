# 第九十三章 Theta 对数导数、拟模 E₂ 与第二类椭圆积分

上一章通过 AGM 给出了第二类积分的精确校正级数。现在给出另一个互补表征：从模 $\lambda$ 导数、theta 产品及 Dedekind eta 的对数导数，推导三个 theta 常数的对数导数，并识别第二类完全椭圆积分含有拟模 Eisenstein 级数 $E_2$ 的成分。这样可通过 nome 级数交叉核验 AGM 输出，而准模修正项也不再只是形式上出现的导数。

## 93.1 Theta 的三常数乘积

沿用 $\tau\in\mathbb H$、$q=e^{\pi i\tau}$，用第88章 theta 产品及 Dedekind eta 的旧定义
$$
\eta(\tau)=e^{\pi i\tau/12}\prod_{n\ge1}(1-q^{2n}).
$$
指数 $q^{1/12}$ 仍明确指 $e^{\pi i\tau/12}$。由三个 theta 三重积，
$$
\theta_2\theta_3\theta_4
=2q^{1/4}\prod_{n\ge1}(1-q^{2n})^3(1+q^{2n})^2(1-q^{4n-2})^2.
$$
利用
$$
\prod_{n\ge1}(1+q^{2n})
=\frac{\prod_{n\ge1}(1-q^{4n})}{\prod_{n\ge1}(1-q^{2n})}
=\frac1{\prod_{n\ge1}(1-q^{4n-2})}
$$
得到
$$
\boxed{\theta_2(\tau)\theta_3(\tau)\theta_4(\tau)=2\eta(\tau)^3.}
$$
所有重排由 $|q|<1$ 的绝对收敛乘积保证（在任意紧子集上尾部偏离一绝对一致可和）。三个 theta 与 eta 都非零；因此对数导数全纯，尽管不用先选择全局对数值的具体分支。

## 93.2 三个对数导数的线性方程

定义微分算子 $\mathfrak D=(\pi i)^{-1}d/d\tau$，对 nome 的整数幂级数等价于 $q\,d/dq$，并记
$$
L_j(\tau)=\frac{\mathfrak D\theta_j(\tau)}{\theta_j(\tau)},\qquad j=2,3,4 .
$$
注意 $\theta_2$ 的级数带有 $e^{\pi i\tau/4}$ 因子，使用 $\tau$ 导数仍没有多值歧义。第91章证明 $\mathfrak D\lambda=\lambda(1-\lambda)\theta_3^4$。由 $\lambda=\theta_2^4/\theta_3^4$、$1-\lambda=\theta_4^4/\theta_3^4$ 及对数导数链式法则，
$$
4(L_2-L_3)=\frac{\mathfrak D\lambda}{\lambda}=\theta_4^4,\qquad
4(L_4-L_3)=\frac{-\mathfrak D\lambda}{1-\lambda}=-\theta_2^4.
$$

第80章定义拟模 Eisenstein 级数
$$
E_2(\tau)=1-24\sum_{n\ge1}\frac{nq^{2n}}{1-q^{2n}},
$$
其中旧的 $e^{2\pi i\tau}$ nome 正是这里的 $q^2$。由 eta 产品对数微分，
$$
\frac{\mathfrak D\eta}{\eta}=\frac1{12}-2\sum_{n\ge1}\frac{nq^{2n}}{1-q^{2n}}=\frac{E_2}{12}.
$$
可逐项微分，因为在 $|q|\le r<1$ 的紧组上 $\sum n r^{2n}/(1-r^{2n})$ 统一收敛。结合 93.1 的乘积，
$$
L_2+L_3+L_4=\frac{E_2}{4}.
$$
这三个线性等式直接决定三个未知对数导数，不需要额外的 theta 微分方程。求解并使用 $\theta_3^4=\theta_2^4+\theta_4^4$，
$$
\boxed{
\begin{aligned}
12L_2&=E_2+\theta_3^4+\theta_4^4,\\
12L_3&=E_2+\theta_2^4-\theta_4^4,\\
12L_4&=E_2-\theta_2^4-\theta_3^4 .
\end{aligned}}
$$
例如 $q\to0$ 时 $L_2\to1/4$、$L_3,L_4\to0$，而 $\theta_2^4\to0$、$\theta_3^4,\theta_4^4,E_2\to1$，核对三个常数分别为 $3,0,0$（除以 $12$）。系数中的 $12$ 与 nome 的半周期约定相关。

## 93.3 由微分公式得到第二类积分

取纯虚轴 $\tau=it$、$m=\lambda(it)\in(0,1)$，$q=e^{-\pi t}=q(m)$。第90、91章给出
$$
\mathsf K(m)=\frac\pi2\theta_3(it)^2,\qquad
\frac{dm}{d\log q}=m(1-m)\theta_3(it)^4 .
$$
沿实 nome 取对数导数，
$$
\frac{d\log\mathsf K}{d\log q}=2L_3(it).
$$
另一方面第91章的椭圆积分导数关系给
$$
\frac{d\log\mathsf K}{d\log q}=
\frac{\mathsf E(m)-(1-m)\mathsf K(m)}{2m(1-m)\mathsf K(m)}
\cdot m(1-m)\theta_3^4 .
$$
所以 $\mathsf E/\mathsf K=1-m+4L_3/\theta_3^4$。将上一节的 $L_3$ 公式代入，使用 $\theta_2^4=m\theta_3^4$、$\theta_4^4=(1-m)\theta_3^4$，得到
$$
\boxed{
\frac{\mathsf E(m)}{\mathsf K(m)}
=\frac{2-m}{3}+\frac{E_2(it)}{3\theta_3(it)^4}.
}
$$
等价地，
$$
\mathsf E(m)=\frac\pi6\left[(2-m)\theta_3(it)^2+\frac{E_2(it)}{\theta_3(it)^2}\right].
$$
这是与第92章 AGM 校正级数相同函数的一种独立表示。此处只在实 $m\in(0,1)$ 采用已建立的实 nome 反演；若在复 $m$ 平面推广积分公式，必须同时注意选择的解析延拓分支。三个 theta 导数恒等式自身则已在整个上半平面成立。

公式也说明 $E_2$ 为何介入：$\mathsf E$ 可由 $\mathsf K$ 的参数导数写出，而 $\mathsf K$ 与 theta₃ 平方相连；对数导数不能由三个 theta 四次幂的差关系完全确定，还须 eta 的乘积给出总和，而这个总和恰是 $E_2/4$。省略该拟模量将丢失真正的第二类信息。

## 93.4 Lambert 级数的严格尾界

对于纯虚轴 $0<q<1$，记 $x=q^2$。将 $E_2$ 的 Lambert 级数截到第 $N$ 项：
$$
\widehat E_2^{(N)}=1-24\sum_{n=1}^N\frac{n x^n}{1-x^n}.
$$
尾部非负项均被减去，所以 $\widehat E_2^{(N)}\ge E_2$。对 $n>N$ 有 $1-x^n\ge1-x^{N+1}>0$，于是
$$
\begin{aligned}
0\le\widehat E_2^{(N)}-E_2
&\le\frac{24}{1-x^{N+1}}\sum_{n=N+1}^\infty n x^n\\
&=\frac{24 x^{N+1}[(N+1)-Nx]}{(1-x^{N+1})(1-x)^2}.
\end{aligned}
$$
末式由几何级数求导得到：$\sum_{n>N} nx^n=x(d/dx)(x^{N+1}/(1-x))$。它给 $E_2$ 的两侧证书。第90章已经给 $\theta_3$、$\theta_2$ 的非负级数两侧界，因此对固定 $q$，可以将 $\theta_3^2,m=\theta_2^4/\theta_3^4,E_2$ 同时包围，并将这些区间代入 93.3 的式子。特别 $E_2$ 在 $q$ 靠近一时可为负，不能简单将其下界除以分母上界就认作比值下界；应按区间算术的四个端点商的最小值和最大值处理（分母严格正）。

还可以直接控制 $\theta_3$ 导数。若 $A=N+1$、$r_0=q^{2N+3}$，由 $n^2\ge(N+1)^2+(2N+3)j$（$n=N+1+j$）与平方展开，
$$
0\le \mathfrak D\theta_3-2\sum_{n=1}^N n^2 q^{n^2}
\le 2q^{A^2}\left[
\frac{A^2}{1-r_0}+\frac{2Ar_0}{(1-r_0)^2}+\frac{r_0(1+r_0)}{(1-r_0)^3}
\right].
$$
因此既可通过 $E_2$ 算出第二类积分，也可用 $\mathsf E/\mathsf K=1-m+4L_3/\theta_3^4$ 直接从 $\theta_3$ 的导数级数求值。两个严格尾证书在同一个 nome 上互相交叉核对。

## 93.5 互补点核验

在 $\tau=i$ 时，$m=1/2$，由第80章的拟模变换 $E_2(-1/\tau)=\tau^2E_2(\tau)+6\tau/(\pi i)$，设 $\tau=i$ 得 $E_2(i)=3/\pi$。代入 93.3 得
$$
\frac{\mathsf E(1/2)}{\mathsf K(1/2)}
=\frac12+\frac1{\pi\theta_3(i)^4}
=\frac12+\frac\pi{4\mathsf K(1/2)^2}.
$$
这恰由第49章的 Legendre 恒等式在互补参数相同处得到：$2\mathsf K(1/2)\mathsf E(1/2)-\mathsf K(1/2)^2=\pi/2$。两种完全不同的数学表征在该对称点给出相同精确关系，构成一个很有用的归一化检查。它同时提醒我们，采用 $q=e^{\pi i\tau}$ 和 $Q=e^{2\pi i\tau}$ 混写时，微分算子的因子 $2$ 会直接破坏该检查。

## 习题

<div data-mb-exercise="ch93-ex01">

由 theta 产品及绝对收敛逐项重排，证明三常数乘积等于 $2\eta^3$，说明 nome 的分支约定。

</div>
<div data-mb-exercise="ch93-ex02">

从模 $\lambda$ 的导数及 eta 的对数导数推出三条 theta 对数导数恒等式，核对 $q\to0$ 的常数项。

</div>
<div data-mb-exercise="ch93-ex03">

由 theta₃ 与 $\mathsf K$ 的关系、nome 参数导数关系，严格推导第二类椭圆积分的 $E_2$ 表示。

</div>
<div data-mb-exercise="ch93-ex04">

推导 Lambert 级数及 $\theta_3$ 导数级数的显式尾界，解释当 $E_2$ 可能为负时如何构造区间除法证书。

</div>
<div data-mb-exercise="ch93-ex05">

利用 $E_2$ 的拟模变换计算 $\tau=i$ 的值，再证明此点第二类椭圆积分的比值与 Legendre 互补恒等式相容。

</div>

[本章习题解答](SOLUTIONS.md#第九十三章)
