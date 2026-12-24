# 第八十八章 Schröder 对数周期的 Mellin–Fourier 系数与 Gamma 乘子

第87章将分枝极限密度分解成一系列幂函数乘以对数周期函数。本章改用对数坐标，把这些周期函数展开为 Fourier 模式。Laplace 变换在每一模式上只乘一个 Gamma 函数值，从而得到密度侧、累计概率侧和 Laplace 侧周期调制的精确对应。Gamma 乘子的非零性保证唯一复原，而指数衰减又解释了为什么数值复原可能极不稳定。

## 88.1 对数周期与三种归一化

保持第86至87章的假设与记号：正整数有限后代生成多项式 $P$、$p=p_1\in(0,1)$、$\mu=P'(1)>1$、$\beta=-\log p/\log\mu>0$、Schröder 极限测度 $\sigma$ 及其卷积密度 $g_\ell$。对整数 $\ell\ge1$，令 $T=\log\mu$、$\omega_n=2\pi n/T$，并设

$$
A_\ell(u)=e^{(1-\ell\beta)u}g_\ell(e^u)=b_\ell(e^u),
\qquad A_\ell(u+T)=A_\ell(u).
$$

第87章已证明 $A_\ell$ 光滑且严格正，故在 $\mathbb R$ 上具有统一的正上下界。其 Fourier 系数记作

$$
a_{\ell,n}=\frac1T\int_0^T A_\ell(u)e^{-i\omega_nu}du,\qquad n\in\mathbb Z.
$$

由于周期函数的任意阶导数连续，分部积分给对任意整数 $k\ge0$ 的估计 $|a_{\ell,n}|\le C_{\ell,k}(1+|n|)^{-k}$。因而 Fourier 级数绝对一致收敛，可逐项微分固定次数，且等于原周期函数（由 Fourier 系数唯一性）。

密度可写为

$$
g_\ell(x)=\sum_{n\in\mathbb Z}a_{\ell,n}x^{\ell\beta-1+i\omega_n},\qquad x>0,
$$

其中复幂使用实对数。分布函数侧周期为

$$
B_\ell(x)=x^{-\ell\beta}\int_0^x g_\ell(v)dv
=\sum_{n\in\mathbb Z}\frac{a_{\ell,n}}{\ell\beta+i\omega_n}x^{i\omega_n}.
$$

逐项积分合法，因为绝对系数和有限且 $v^{\ell\beta-1}$ 在零处可积。可见从密度到累积分布，每个模式乘以 $(\ell\beta+i\omega_n)^{-1}$：模式相位和幅值都会发生改变。

## 88.2 Laplace 变换的对角化

定义 Laplace 侧对数周期

$$
C_\ell(u)=e^{\ell\beta u}\int_0^\infty e^{-e^u x}g_\ell(x)dx.
$$

原点附近的幂界及无穷端指数核保证积分有限。令 $r=e^u x$，得

$$
C_\ell(u)=\int_0^\infty e^{-r}r^{\ell\beta-1}A_\ell(\log r-u)dr.
$$

它同样是 $T$ 周期，但自变量方向与密度侧相反。按 Fourier 基 $e^{-i\omega_nu}$ 记其系数 $c_{\ell,n}$。展开并积分，得到精确恒等式

$$
C_\ell(u)=\sum_{n\in\mathbb Z}c_{\ell,n} e^{-i\omega_nu},\qquad
\boxed{c_{\ell,n}=\Gamma(\ell\beta+i\omega_n)a_{\ell,n}.}
$$

证明只需绝对可积性：$\sum_n|a_{\ell,n}|<\infty$，每个模式的积分绝对值不超过 $\Gamma(\ell\beta)$，故求和积分可交换。这里 $\Gamma(z)=\int_0^\infty e^{-r}r^{z-1}dr$ 对 $\operatorname{Re}z>0$ 定义。

第80章计算 $\int e^{-tx}d\sigma(x)=K(L(t))$，其中 $L(t)=\mathbb E e^{-tW}$、$K$ 是 Schröder 函数。由卷积的 Laplace 乘法，

$$
C_1(u)=e^{\beta u}K(L(e^u)),\qquad C_\ell(u)=C_1(u)^\ell.
$$

因此卷积周期密度的各 Fourier 系数可直接由 $c_{1,n}$ 的离散卷积求得：

$$
\Gamma(\ell\beta+i\omega_n)a_{\ell,n}
=\sum_{n_1+\cdots+n_\ell=n}\prod_{j=1}^\ell\Gamma(\beta+i\omega_{n_j})a_{1,n_j}.
$$

右侧绝对收敛，因为 $c_{1,n}$ 绝对可和。这比直接在原尺度对卷积积分更适合逐频率比较。

## 88.3 Gamma 乘子无零性

为使上述关系可反演，需要知道 Gamma 函数在相关半平面没有零点。给出只使用积分与有限乘积的证明。对 $\operatorname{Re}z>0$，分部积分或归纳可得

$$
\int_0^1 v^{z-1}(1-v)^m dv=\frac{m!}{z(z+1)\cdots(z+m)}.
$$

令 $r=mv$，并令整数 $m\to\infty$。因为 $(1-r/m)^m\mathbf1_{[0,m]}(r)\le e^{-r}$，由支配收敛，

$$
\Gamma(z)=\lim_{m\to\infty}\frac{m!\,m^z}{z(z+1)\cdots(z+m)}.
$$

为排除这个极限为零，把有限乘积写成

$$
\frac1z m^z\prod_{j=1}^m(1+z/j)^{-1}.
$$

在 $\operatorname{Re}z>0$ 时每个 $1+z/j$ 的实部正，取主对数。对固定 $z$，级数 $\sum_{j\ge1}[\log(1+z/j)-z/j]$ 绝对收敛（尾项 $O_z(j^{-2})$）；同时 $\log m-\sum_{j=1}^m 1/j$ 有有限极限，后者可由积分比较和调和和差的单调性得到。因此上面乘积为 $1/z$ 乘一个指数，其指数有有限极限，故极限非零。

于是可严格反演每个模式：

$$
a_{\ell,n}=\frac{c_{\ell,n}}{\Gamma(\ell\beta+i\omega_n)}.
$$

因此 $A_1$ 恒定当且仅当 $C_1$ 恒定，也当且仅当累计周期 $B_1$ 恒定。这里的结论是一条等价判据：它不会自动决定某个具体后代多项式的周期究竟是否恒定。

## 88.4 指数平滑及逆问题不稳定性

**命题（Gamma 乘子的指数界）。** 对 $\gamma>0,\,0<\theta<\pi/2$，有

$$
|\Gamma(\gamma+i\omega)|\le
\Gamma(\gamma)(\cos\theta)^{-\gamma}e^{-\theta|\omega|},\qquad\omega\in\mathbb R.
$$

**证明。** 在复平面右半部用主支幂函数，把 Euler 积分的正轴旋转至角度 $\vartheta=\theta\operatorname{sgn}\omega$（$\omega=0$ 时可取任意 $\vartheta$）。Cauchy 定理在由两条射线和半径 $\epsilon,R$ 的圆弧构成的扇形内适用。固定 $z=\gamma+i\omega$ 时，小圆弧积分的模至多常数乘 $\epsilon^\gamma$，大圆弧积分的模至多常数乘 $R^\gamma e^{-R\cos\theta}$，两者均消失。得到

$$
\Gamma(z)=e^{i\vartheta z}\int_0^\infty e^{-r e^{i\vartheta}} r^{z-1}dr.
$$

取绝对值，用 $|e^{i\vartheta z}|=e^{-\theta|\omega|}$，以及 $\int_0^\infty e^{-r\cos\theta}r^{\gamma-1}dr=(\cos\theta)^{-\gamma}\Gamma(\gamma)$，即证。

由此，对于每个固定 $\ell$，Laplace 周期系数 $c_{\ell,n}$ 至少具有任何宽度 $\theta<\pi/2$ 的指数衰减。因此其 Fourier 级数在复 $u$ 平面条带 $|\operatorname{Im}u|<\pi/2$ 上的任意紧子条带正常收敛为全纯函数，原始周期 $C_\ell(u)$ 是其在实轴上的限制。具体地，给定紧子条带高度 $\theta_0<\pi/2$，选 $\theta_0<\theta<\pi/2$ 使用上述界，每个模式在该条带的模仍被常数乘 $e^{-(\theta-\theta_0)|\omega_n|}|a_{\ell,n}|$ 主控。

反演因此是指数病态的。为精确表述这一性质，在所有正光滑 $T$ 周期函数上定义 Laplace 平滑算子

$$
(\mathscr L_\gamma A)(u)=\int_0^\infty e^{-r}r^{\gamma-1}A(\log r-u)\,dr .
$$

取 $A_0=1$，$A_N(u)=1+\tfrac12\cos(\omega_Nu)$（$N\ge1$），它们都光滑且有共同正下界 $1/2$。输入一致范数差为 $1/2$，而输出满足

$$
\|\mathscr L_\gamma A_N-\mathscr L_\gamma A_0\|_\infty
=\tfrac12|\Gamma(\gamma+i\omega_N)|\le C_\theta e^{-\theta|\omega_N|}\to0.
$$

因此即使只在正周期函数类上，逆算子在一致范数意义下也没有连续稳定性。该例并未声称这些任意周期函数都能出自真实的分枝后代多项式；它解释的是在没有额外先验约束时，Laplace 到密度周期的 Fourier 反演本身具有怎样的病态性。

## 习题

<div data-mb-exercise="ch88-ex01">

从密度的对数周期 Fourier 展开推出累计周期和 Laplace 周期的系数公式，明确核对两者使用的指数 $e^{i\omega_nu}$ 与 $e^{-i\omega_nu}$ 的区别。

</div>
<div data-mb-exercise="ch88-ex02">

若 $A_1(u)=A>0$ 为常数，利用卷积 Laplace 系数关系计算 $A_\ell$，并直接用 Beta 积分验证 $g_1*g_1$ 的结果。

</div>
<div data-mb-exercise="ch88-ex03">

设 $A_1(u)=A(1+\delta\cos(\omega_1u))$，其中 $0<\delta<1$（只作为正周期函数模型）。写出 $C_1$ 的全部非零 Fourier 系数，再计算 $C_1^2$ 的二次谐波及常数项。由 Gamma 乘子反演写出 $A_2$ 的对应系数。

</div>
<div data-mb-exercise="ch88-ex04">

详细证明 Gamma 积分的 Euler 有限乘积极限，并说明指数中的级数收敛为何排除正半平面的零点。

</div>
<div data-mb-exercise="ch88-ex05">

若 $\mathscr L_\gamma A$ 的第 $n$ 个 Fourier 系数测量误差为 $\epsilon_n$，给出反演时该模式的误差因子；由指数界说明高频模式为什么需要指数级精度。这里不要求 $\epsilon_n$ 来自某个特定后代多项式。

</div>

[本章习题解答](SOLUTIONS.md#第八十八章)
