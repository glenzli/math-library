# 第二章　Volterra 方程为什么不怕迭代太多次

设一条曲线在时刻 $t$ 的值，等于已知输入加上对它过去数值的积分。先把积分里的未知曲线当成已知输入，算出第一轮；再把第一轮结果代回去，就能继续迭代。但若积分前的系数很大，每一轮误差会不会反而更大？关键是所有积分都只往过去取值。多做一次积分，就多加一条时间先后约束，最后留下的不是一个方盒，而是一个不断变薄的有序区域。

## 2.1 三角形上的积分算子

**定义 2.1（第二类 Volterra 方程）。** 设 $T>0$，核 $K$ 在闭三角形 $\Delta_T=\{(t,s):0\le s\le t\le T\}$ 上实值连续，$f\in C[0,T]$、$\lambda\in\mathbb R$。求连续函数 $u$，使
$$
u(t)=f(t)+\lambda(Vu)(t),\qquad
(Vu)(t)=\int_0^t K(t,s)u(s)\,ds \quad (0\le t\le T).
$$
未知量既在积分号外也在积分号内，所以称为第二类。$C[0,T]$ 使用一致范数 $\|v\|_\infty=\max_{0\le t\le T}|v(t)|$；记 $M=\max_{\Delta_T}|K|$。

$V$ 把连续函数送到连续函数。具体地，若 $t'\ge t$，对 $(Vu)(t')-(Vu)(t)$ 在 $[0,t]$ 上比较核在两个时刻的取值，在 $[t,t']$ 上单独估积分。前一部分由核在紧三角形上的一致连续性趋零，后一部分的绝对值至多为 $M\|u\|_\infty(t'-t)$。并且 $\|Vu\|_\infty\le MT\|u\|_\infty$，所以 $V$ 是有界线性算子。

**引理 2.2（迭代积分的阶乘界）。** 在定义 2.1 的条件下，设 $V^0=I$。对每个整数 $n\ge0$ 及 $g\in C[0,T]$，
$$
|(V^n g)(t)|\le \|g\|_\infty\frac{M^n t^n}{n!},\qquad
\|V^n\|\le\frac{(MT)^n}{n!}.
$$

**证明。** $n=0$ 时第一式就是一致范数界。若第 $n$ 次的界已知，则
$$
|V^{n+1}g(t)|\le \int_0^t M\|g\|_\infty\frac{M^n s^n}{n!}\,ds
=\|g\|_\infty\frac{M^{n+1}t^{n+1}}{(n+1)!}.
$$
对 $t$ 取上界即得算子范数界。新的 $n+1$ 来自把 $s^n$ 积到 $t$，不是假设每次应用 $V$ 都会缩小范数。

**定理 2.3（任意实参数下的解与误差界）。** 定义 2.1 的方程对每个实数 $\lambda$ 有唯一连续解，且
$$
u=\sum_{n=0}^{\infty}\lambda^n V^n f .
$$
记 $c=|\lambda|MT$，取到第 $j$ 项（含 $n=j$）的部分和为 $u_j$，则
$$
\|u_j-u\|_\infty\le\|f\|_\infty e^c\frac{c^{j+1}}{(j+1)!}.
$$
若核与参数固定、输入从 $f$ 改为 $\widetilde f$，相应解满足 $\|u-\widetilde u\|_\infty\le e^c\|f-\widetilde f\|_\infty$。

**证明。** 由引理 2.2，$\sum_{n=0}^\infty\lambda^nV^n$ 在算子范数中绝对收敛，范数不超过 $e^c$。这使用了 $C[0,T]$ 在一致范数下完备，故其有界算子空间也完备。把有限和在任一边乘上 $I-\lambda V$，逐项抵消后得到 $I-\lambda^{j+1}V^{j+1}$，后项范数趋于零。取极限，级数恰是双侧逆，于是得到存在唯一及输入稳定性。对尾项，因 $(j+1+\ell)!\ge(j+1)!\ell!$，
$$
\sum_{n=j+1}^\infty\frac{c^n}{n!}\le\frac{c^{j+1}}{(j+1)!}\sum_{\ell=0}^\infty\frac{c^\ell}{\ell!}.
$$
乘以 $\|f\|_\infty$ 就得到所述误差界。

## 2.2 把所有迭代合成一个核

**定义 2.4（迭代核与解算核）。** 设 $K_1=K$，对整数 $n\ge1$ 定义
$$
K_{n+1}(t,s)=\int_s^t K(t,r)K_n(r,s)\,dr,\qquad
R_\lambda(t,s)=\sum_{n=1}^{\infty}\lambda^n K_n(t,s).
$$
此处把 $\lambda$ 的幂包含在 $R_\lambda$ 中。

**命题 2.5（解算核公式）。** 各 $K_n$ 在 $\Delta_T$ 上连续，且
$$
|K_n(t,s)|\le M^n\frac{(t-s)^{n-1}}{(n-1)!}
\quad(n\ge1).
$$
$R_\lambda$ 一致收敛并满足 $|R_\lambda(t,s)|\le|\lambda|M e^{|\lambda|M(t-s)}$，定理 2.3 的解可写为
$$
u(t)=f(t)+\int_0^t R_\lambda(t,s)f(s)\,ds.
$$

**证明。** 核的连续性可归纳检查：在递推中令 $r=s+\theta(t-s)$，将积分写成固定区间 $\theta\in[0,1]$ 上的连续函数积分，并乘上 $t-s$。点态估计从 $|K_1|\le M$ 开始，归纳时将 $M\cdot M^n(r-s)^{n-1}/(n-1)!$ 从 $r=s$ 积到 $r=t$，得到下一阶。另一方面，对 $V^{n+1} f=V(V^n f)$，改变积分顺序，
$$
\int_0^t K(t,r)\!\int_0^r K_n(r,s)f(s)\,ds\,dr
=\int_0^t\left(\int_s^t K(t,r)K_n(r,s)\,dr\right)f(s)\,ds.
$$
由于被积函数在有界三角形上连续，此处可以用 Fubini 定理。由归纳得到 $K_n$ 是 $V^n$ 的核。核估计保证指数级数的一致收敛和所述上界，故可把定理 2.3 的和逐项积分，取得所需公式。

**例题 2.6（一次斜坡核产生哪些函数）。** 取 $K(t,s)=t-s$、$f(t)=1$。对整数 $j\ge0$，直接积分得
$$
\int_0^t(t-s)s^j\,ds=\frac{t^{j+2}}{(j+1)(j+2)}.
$$
于是 $V^n 1=t^{2n}/(2n)!$，解为 $\sum_{n\ge0}\lambda^n t^{2n}/(2n)!$。当 $\lambda>0$，这等于 $\cosh(\sqrt{\lambda}\,t)$；当 $\lambda<0$，等于 $\cos(\sqrt{-\lambda}\,t)$；当 $\lambda=0$，它等于 $1$。也可从方程求导核对：$u'= \lambda\int_0^t u(s)\,ds$，所以 $u''=\lambda u$、$u(0)=1$、$u'(0)=0$。在这个例子里，积分式把二阶方程的两个初值包含在内。

## 2.3 核只看时间差时，Laplace 变换可以相乘

**定义 2.7（半轴卷积）。** 对连续函数 $g,f:[0,\infty)\to\mathbb R$，定义
$$
(g*f)(t)=\int_0^t g(t-r)f(r)\,dr.
$$
核取 $K(t,r)=g(t-r)$ 时，Volterra 积分项就是卷积。对一般的 $K(t,r)$，不能把积分当作两个一元函数的卷积。

**命题 2.8（卷积的 Laplace 变换）。** 设 $|g(t)|\le M_g e^{a t}$、$|f(t)|\le M_f e^{b t}$，两函数为实值连续。则 $g*f$ 连续，且具有指数阶。对每个实数 $s>\max(a,b)$，
$$
\mathcal L(g*f)(s)=\mathcal Lg(s)\,\mathcal Lf(s).
$$

**证明。** 连续性可像定义 2.1 后那样在每个有限区间验证。卷积绝对值至多 $M_gM_f\,t e^{\max(a,b)t}$，故具有任意严格大于 $\max(a,b)$ 的指数增长界。对变换中的双重积分，令 $v=t-r$。其绝对值积分被分成
$$
\int_0^\infty\!\!\int_0^\infty e^{-s(v+r)}|g(v)|\,|f(r)|\,dv\,dr
=\left(\int_0^\infty e^{-sv}|g(v)|\,dv\right)
 \left(\int_0^\infty e^{-sr}|f(r)|\,dr\right)<\infty .
$$
有限性来自第一章的指数阶估计。因此 Fubini 定理允许换序，将两绝对值去掉后同样分解，得到公式。

**引理 2.9（连续指数阶函数由变换唯一确定）。** 若连续的指数阶函数 $f$ 在所有充分大的实数 $s$ 上满足 $\mathcal Lf(s)=0$，则 $f=0$。

**证明。** 取足够大的实数 $p$，使 $\mathcal Lf(p+n)=0$ 对所有整数 $n\ge0$ 成立，且 $p$ 超过 $f$ 的指数增长界。代换 $x=e^{-t}$，令 $q(x)=x^{p-1}f(-\log x)$（$0<x\le1$）。由指数阶界，$q\in L^1(0,1)$，并且
$$
0=\mathcal Lf(p+n)=\int_0^1 x^n q(x)\,dx .
$$
于是 $q$ 对每个多项式的积分都为零。由 Weierstrass 一致逼近定理与 $q$ 的绝对可积性，$\int_0^1 \varphi q=0$ 对每个连续函数 $\varphi$ 也成立。若 $q$ 在 $(0,1]$ 某点不为零，由连续性可在邻近的一个闭子区间上取非零、非负的连续测试函数，使 $q$ 在其支撑上保持严格同号。这会给出非零积分，矛盾，故 $q=0$。换回变量得 $f=0$。

**定理 2.10（半轴卷积方程的变换式）。** 设 $f,g$ 如命题 2.8，求连续解 $u=f+\lambda g*u$。有唯一半轴解，且若 $d=\max(a,b)$，则
$$
|u(t)|\le M_f e^{(d+|\lambda|M_g)t},\qquad
\mathcal Lu(s)=\frac{\mathcal Lf(s)}{1-\lambda\mathcal Lg(s)}
\quad(s>d+|\lambda|M_g).
$$

**证明。** 对任意有限的 $T$，定理 2.3 给出唯一解。不同 $T$ 的解在重叠区间相同，因为方程只取之前的值，故拼成唯一半轴解。把方程乘以 $e^{-dt}$，得到未知量 $e^{-dt}u(t)$ 的 Volterra 方程，其输入 $e^{-dt}f(t)$ 一致有界于 $M_f$，核 $e^{-d(t-r)}g(t-r)$ 一致有界于 $M_g$。在区间 $[0,t]$ 上用定理 2.3 的逆范数界，就有 $|e^{-dt}u(t)|\le M_f e^{|\lambda|M_g t}$。现在对足够大的实数 $s$ 取变换，命题 2.8 给出 $\mathcal Lu=\mathcal Lf+\lambda\mathcal Lg\,\mathcal Lu$。在题设的 $s$ 范围内，$|\lambda\mathcal Lg(s)|\le |\lambda|M_g/(s-a)<1$，因此可除。这个范围足以作变换，但不是每一个例子实际收敛的最宽范围。

**例题 2.11（衰减记忆核）。** 取 $f(t)=1$、$g(t)=e^{-bt}$，其中 $b\ge0$。由定理 2.10，对充分大的 $s$，
$$
\mathcal Lu(s)=\frac{s+b}{s(s+b-\lambda)}
=\frac1s+\frac{\lambda}{s(s-(\lambda-b))}.
$$
若 $\lambda\ne b$，将后一项拆成两个一阶分式并用第一章的指数函数变换，得到 $u(t)=1+\lambda(e^{(\lambda-b)t}-1)/(\lambda-b)$；若 $\lambda=b$，用 $1/s^2=\mathcal L(t)(s)$ 得到 $u(t)=1+\lambda t$。引理 2.9 保证这些连续的指数阶候选就是原解。两种情形在 $t=0$ 都给出 $u(0)=1$。

这里能把变换化为乘积，靠的是核只取决于时间差；而能在所有 $\lambda$ 上构造解，靠的是积分区域的三角形结构。下一章改变的是后者：积分总取整个区间，于是某些参数会让方程失去唯一解。

## 继续阅读

- Hermann Brunner，[Volterra Integral Equations](https://www.cambridge.org/core/books/volterra-integral-equations/7046C767D498B31F59FE600A2F1892DD)，从经典核和迭代方法继续讨论更广的 Volterra 方程。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1（常核的解算核）。** 对 $K(t,s)=1$，算出每个 $K_n$ 与 $R_\lambda$。当 $f(t)=t$ 时，求唯一解，分别处理 $\lambda=0$ 与 $\lambda\ne0$。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2（不能写成卷积的核）。** 取 $K(t,s)=t$、$f(t)=1$。计算 $K_n(t,s)$ 和 $R_\lambda(t,s)$。再令 $y(t)=\int_0^t u(s)\,ds$，把方程变成一个一阶初值问题，用它核对所得解。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3（用残差估计误差）。** 对定义 2.1 的 $V$ 与任意连续候选 $v$，记残差 $r=f+\lambda Vv-v$。用 $\|r\|_\infty$ 给出 $v$ 到真解的误差界。若 $\widetilde V$ 的核 $\widetilde K$ 与 $K$ 的一致差至多 $\epsilon$，且 $\widetilde u=f+\lambda\widetilde V\widetilde u$，进一步把 $\|\widetilde u-u\|_\infty$ 用 $\epsilon,\|f\|_\infty,T,\lambda,\|K\|_\infty,\|\widetilde K\|_\infty$ 控制。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4（直接积分和变换核对）。** 对 $f(t)=t$、$g(t)=e^{-t}$，直接算出 $(f*g)(t)$。再分别用卷积公式和直接对该结果变换，算出其 Laplace 变换，并判断这个非负函数的变换在哪些实数 $s$ 收敛。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5（增长估计可以不尖锐）。** 在半轴上解 $u(t)=e^{-t}+\lambda\int_0^t e^{-(t-r)}u(r)\,dr$。一次用 $v(t)=e^tu(t)$ 化为常核方程，一次用变换。求真解的 Laplace 变换实际收敛范围，并与定理 2.10 的充分范围比较。

</div>
