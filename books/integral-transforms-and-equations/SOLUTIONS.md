# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 例 1.7 的估计取 $\delta=2$ 得 $t\le e^{2t}/2$；另有 $1\le e^{2t}$。因此 $f,g$ 可共同取增长指数 $2$。当 $s>2$ 时，由命题 1.5 和例 1.3、1.6、1.7，
$$
(\mathcal L f)(s)=\frac{1}{s-2}+\frac1{s^2},
\qquad
(\mathcal L g)(s)=\frac{1}{s-2}-\frac1s.
$$
若 $s\le 2$，则 $e^{-st}f(t)\ge e^{(2-s)t}\ge 1$。对 $g$，当 $t\ge (\log 2)/2$ 时，$e^{2t}-1\ge e^{2t}/2$，从而 $e^{-st}g(t)\ge e^{(2-s)t}/2\ge 1/2$。这两个积分都发散到 $+\infty$，故各自的收敛范围恰为 $s>2$。

先在时间变量中相减则得到 $(f-g)(t)=t+1$。给定 $s>0$，对 $t$ 项取例 1.7 中的指数 $s/2$，对常数项取指数 $0$，于是命题 1.5 给出
$$
(\mathcal L(f-g))(s)=\frac{1}{s^2}+\frac1s.
$$
当 $s\le 0$ 时，$(t+1)e^{-st}\ge 1$，故积分发散，差函数的收敛范围恰为 $s>0$。在 $0<s\le 2$ 时，抵消发生在截断积分取极限之前；此时两个原变换都不是有限的数，不能把它们相减。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 因为 $0<h(t)\le e^{at}$，所以 $M=1$、指数 $a$ 可用。要排除更小的指数，先注意：对任意 $\delta>0$ 和 $t\ge 1$，利用例 1.7 中的 $e^x\ge x$，
$$
\frac{e^{\delta t}}{(1+t)^2}
=\frac{(e^{\delta t/3})^3}{(1+t)^2}
\ge \frac{(\delta t/3)^3}{4t^2}
=\frac{\delta^3t}{108}.
$$
若 $b<a$，取 $\delta=a-b$，就得到 $e^{-bt}h(t)\ge (a-b)^3t/108$ 对 $t\ge 1$ 成立。这个比值没有有限上界，故不存在 $M>0$ 使 $h(t)\le Me^{bt}$ 对所有 $t\ge 0$ 成立。

当 $s>a$ 时，由命题 1.2，积分绝对收敛。当 $s=a$ 时，
$$
\int_0^R e^{-at}h(t)\,dt
=\int_0^R \frac{dt}{(1+t)^2}
=1-\frac1{1+R}\longrightarrow 1.
$$
当 $s<a$ 时，在前面的不等式中取 $\delta=a-s$，可知被积函数在 $[1,\infty)$ 上不小于 $(a-s)^3t/108$，故积分发散。原积分的收敛范围是 $s\ge a$，且在端点处也绝对收敛。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 两函数都是 $C^1$ 的，绝对值不超过 $1$。由 $u'=\omega v$、$v'=-\omega u$，两个导数的绝对值不超过 $|\omega|$，所以四个函数都可用指数 $0$ 控制。任取 $s>0$，记 $S=(\mathcal L u)(s)$、$C=(\mathcal L v)(s)$。由命题 1.8 和命题 1.5，结合 $u(0)=0$、$v(0)=1$，得
$$
sS=\omega C,\qquad sC-1=-\omega S.
$$
将第一式乘以 $s$，再代入 $sC=1-\omega S$，得到 $(s^2+\omega^2)S=\omega$。因为 $s>0$，所以 $s$ 和 $s^2+\omega^2$ 都不为零，进而
$$
(\mathcal L u)(s)=\frac{\omega}{s^2+\omega^2},
\qquad
(\mathcal L v)(s)=\frac{s}{s^2+\omega^2}.
$$
推导没有除以 $\omega$。当 $\omega=0$ 时，两式分别为 $0$ 和 $1/s$，与例 1.6 对零函数和常数 $1$ 的计算一致。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 同一表达式在整个实轴上都是连续可微的，限制到 $[0,\infty)$ 后满足零点处的右导数要求。又有 $|f(t)|\le 1$，所以按定义 1.1，$f$ 可取 $M=1$、指数 $0$。链式法则给出
$$
f'(t)=2t e^{t^2}\cos(e^{t^2}).
$$
对正整数 $n$，取 $t_n=\sqrt{\log(2\pi n)}$。此时余弦等于 $1$，且 $t_n\to\infty$。对任意 $b\in\mathbb R$，
$$
\frac{|f'(t_n)|}{e^{bt_n}}
=2t_n e^{t_n^2-bt_n}\longrightarrow+\infty,
$$
因为当 $t_n\ge 2|b|$ 时，$t_n^2-bt_n\ge t_n^2/2$。因此，无论选什么 $b$，都没有有限的常数能控制这个比值，$f'$ 不具有指数阶。这说明命题 1.8 中对 $f'$ 的增长假设不能从 $f$ 的有界性推出。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 用乘积法则将方程改写成 $(e^{-\lambda t}y(t))'=1$。从 $0$ 积到 $t$ 得 $e^{-\lambda t}y(t)-c=t$，所以
$$
y(t)=(c+t)e^{\lambda t}.
$$
这个函数为 $C^1$，初值为 $c$，且乘以 $e^{-\lambda t}$ 后的导数等于 $1$，故确实满足原方程。反过来，每个解都必须满足刚才的积分等式。

任取 $s>\lambda$，令 $\delta=(s-\lambda)/2$，$K=|c|+\delta^{-1}$。由例 1.7 的估计以及 $e^{\delta t}\ge 1$，对所有 $t\ge 0$ 都有
$$
|y(t)|\le K e^{(\lambda+\delta)t},\qquad
|y'(t)|\le (|\lambda|K+1)e^{(\lambda+\delta)t}.
$$
第二个界用到了 $y'=\lambda y+e^{\lambda t}$。因为 $\lambda+\delta<s$，命题 1.8 适用。记 $Y(s)=(\mathcal L y)(s)$，由命题 1.5、1.8 及例 1.3，从方程得到
$$
(s-\lambda)Y(s)-c=\frac{1}{s-\lambda},
\qquad
Y(s)=\frac{c}{s-\lambda}+\frac{1}{(s-\lambda)^2}.
$$

直接用显式解时，被积函数为 $(c+t)e^{-(s-\lambda)t}$。令 $\sigma=s-\lambda>0$，在有限区间上将积分拆成常数项和 $t$ 项，再由例 1.6、1.7 取极限，得到 $c/\sigma+1/\sigma^2$，与方程给出的结果相同。

若 $s\le\lambda$，则当 $t\ge |c|+1$ 时，$c+t\ge 1$ 且 $e^{(\lambda-s)t}\ge 1$。因此被积函数 $(c+t)e^{(\lambda-s)t}$ 在该半轴上不小于 $1$，尾积分趋于 $+\infty$。无论初值 $c$ 取什么实数，原积分都恰在 $s>\lambda$ 时收敛。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** $K_1(t,s)=1$。若 $K_n(t,s)=(t-s)^{n-1}/(n-1)!$，则
$$
K_{n+1}(t,s)=\int_s^t\frac{(r-s)^{n-1}}{(n-1)!}\,dr
=\frac{(t-s)^n}{n!}.
$$
因此对所有 $n\ge1$ 公式成立，且 $R_\lambda(t,s)=\lambda e^{\lambda(t-s)}$。当 $\lambda=0$，方程立即给出 $u(t)=t$。当 $\lambda\ne0$，命题 2.5 给出
$$
u(t)=t+\lambda\int_0^t e^{\lambda(t-s)}s\,ds
=\frac{e^{\lambda t}-1}{\lambda},
$$
最后一式可对积分分部积分得到。这个解满足 $u(0)=0$、$u'=1+\lambda u$，也是将原积分方程求导后的初值问题。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 对每个 $n\ge1$ 猜测
$$
K_n(t,s)=t\,\frac{\bigl((t^2-s^2)/2\bigr)^{n-1}}{(n-1)!}.
$$
$n=1$ 时是原核。由递推式，第 $n+1$ 个核等于
$$
\int_s^t t r \frac{\bigl((r^2-s^2)/2\bigr)^{n-1}}{(n-1)!}\,dr
=t\,\frac{\bigl((t^2-s^2)/2\bigr)^n}{n!}.
$$
因此归纳完成，且 $R_\lambda(t,s)=\lambda t e^{\lambda(t^2-s^2)/2}$。代 $f=1$ 得
$$
u(t)=1+\lambda t e^{\lambda t^2/2}\int_0^t e^{-\lambda s^2/2}\,ds.
$$
另一方面，$y'=u=1+\lambda t y$、$y(0)=0$。乘上积分因子 $e^{-\lambda t^2/2}$ 后，左边变成 $(e^{-\lambda t^2/2}y)'$，积分给出 $y=e^{\lambda t^2/2}\int_0^t e^{-\lambda s^2/2}\,ds$，再取 $u=1+\lambda t y$ 就回到同一结果。沿着 $t-s$ 固定的一条线，核 $t$ 一般仍变化，所以它不是卷积核。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 对 $A=I-\lambda V$，$Au=f$，而 $r=f-Av=A(u-v)$。由定理 2.3 的逆范数界，
$$
\|v-u\|_\infty\le e^{|\lambda|\|K\|_\infty T}\|r\|_\infty .
$$
令 $v=\widetilde u$，由 $\widetilde u=f+\lambda\widetilde V\widetilde u$ 知 $r=\lambda(V-\widetilde V)\widetilde u$。积上长度至多 $T$，所以
$$
\|r\|_\infty\le |\lambda| T\epsilon\,\|\widetilde u\|_\infty
\le|\lambda|T\epsilon\,e^{|\lambda|\|\widetilde K\|_\infty T}\|f\|_\infty .
$$
把两界相乘，得到 $\|\widetilde u-u\|_\infty\le|\lambda| T\epsilon e^{|\lambda|T(\|K\|_\infty+\|\widetilde K\|_\infty)}\|f\|_\infty$。不需要假设 $\epsilon$ 很小才有解；小 $\epsilon$ 只用来让误差界变小。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 直接积分，
$$
(f*g)(t)=\int_0^t (t-r)e^{-r}\,dr=t-1+e^{-t}.
$$
对 $s>0$，卷积公式得到 $\mathcal L(f*g)(s)=1/(s^2(s+1))$；使用命题 2.8 时，$t$ 的指数上界可以取任意正的指数，从而可选得比 $s$ 小。直接变换也得
$$
\frac1{s^2}-\frac1s+\frac1{s+1}=\frac{1}{s^2(s+1)}.
$$
对于 $t\ge2$，$t-1+e^{-t}\ge t/2$。若 $s\le0$，变换的被积函数 在该范围内至少是 $t/2$，故积分发散。所以实收敛范围恰是 $s>0$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 乘上 $e^t$ 得 $v=1+\lambda\int_0^t v(r)\,dr$，所以 $v'=\lambda v$、$v(0)=1$，从而 $u(t)=e^{(\lambda-1)t}$。反代同样核对了初值对应的积分方程。另一方面，取变换后
$$
\mathcal Lu(s)=\frac{1/(s+1)}{1-\lambda/(s+1)}=\frac1{s+1-\lambda}
$$
在充分大的 $s$ 成立，与该解的变换相同；可用引理 2.9 验证其唯一性。真解的变换积分是 $\int_0^\infty e^{-(s+1-\lambda)t}dt$，故实际收敛范围是 $s>\lambda-1$。取 $a=b=-1$、$M_g=1$，定理 2.10 的充分范围为 $s>-1+|\lambda|$，$\lambda\ge0$ 时两者相同，$\lambda<0$ 时充分范围比实际范围窄。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 令 $d=\int_0^1u(t)\,dt$。则方程是 $u=f+\lambda d$，积分得 $(1-\lambda)d=\int_0^1 f$。对 $f(x)=x$，右边为 $1/2$，所以 $\lambda\ne1$ 时唯一解为 $u(x)=x+\lambda/[2(1-\lambda)]$，$\lambda=1$ 时标量方程矛盾，因而无解。改用 $f(x)=x-1/2$ 后，$\lambda=1$ 时任意 $d\in\mathbb R$ 均可，全部解为 $u=x-1/2+d$。齐次空间是常数函数，与它正交要求 $\int_0^1u=0$，所以唯一正交解为 $u=x-1/2$。这个核的算子满足 $\mathcal K^2=\mathcal K$；在 $[0,1]$ 上其幂的范数不会像 Volterra 算子那样按阶乘变小。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** $\mathcal Ku=\int_0^1 u(t)\,dt+x\int_0^1 tu(t)\,dt$，所以像落在 $E=\operatorname{span}\{1,x\}$ 中。若 $Au=0$ 且 $u\ne0$，则 $\lambda\ne0$ 且 $u=\lambda\mathcal Ku$ 属于 $E$。在基底 $(1,x)$ 下，$\mathcal K|_E$ 的矩阵为
$$
B=\begin{pmatrix}1&1/2\\1/2&1/3\end{pmatrix}.
$$
其迹为 $4/3$，行列式为 $1/12$，两个特征值为 $\mu_\pm=(4\pm\sqrt{13})/6$，皆为正。齐次方程有非零解当且仅当 $\lambda=1/\mu_+$ 或 $1/\mu_-$。

核对称，所以在共振参数需 $f$ 与相应的齐次空间正交。设对应特征函数是 $\alpha+\beta x$，由矩阵第一行知 $\alpha+\beta/2=\mu_\pm\alpha$。若 $\alpha=0$，第一行迫使 $\beta=0$，因此 $\alpha\ne0$，且 $\int_0^1(\alpha+\beta x)\,dx=\mu_\pm\alpha\ne0$。故 $f(x)=1$ 在这两个参数下都不满足相容条件，无解。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 直接代入，
$$
K^2u=\phi\langle\psi,\phi\rangle\langle\psi,u\rangle=0.
$$
因此 $(I-\lambda K)(I+\lambda K)=(I+\lambda K)(I-\lambda K)=I$，逆恰为 $I+\lambda K$，对任意 $\lambda$ 成立。例子中 $\int_0^1(x-1/2)\,dx=0$，故满足假设，而 $K1=x-1/2\ne0$。由 Cauchy–Schwarz 不等式，$\|K\|=\|\phi\|_2\|\psi\|_2$，等号可取 $u=\psi/\|\psi\|_2$ 验证。在本例该值为 $1/\sqrt{12}$，所以 $|\lambda|>\sqrt{12}$ 时 $\|\lambda K\|>1$，方程仍有唯一解。$\|\lambda K\|<1$ 只是普通 Neumann 级数收敛的一种充分条件，而这里级数因 $K^2=0$ 直接截断。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 连续核在紧正方形上均匀连续，故 $\|K_j-K\|_\infty\to0$。$K_j$ 可以写成有限和 $\sum_{i,l}a_{il}\mathbf 1_{I_i}(x)\mathbf 1_{J_l}(t)$，其中 $I_i,J_l$ 是网格区间，因此 $\mathcal K_j u$ 位于由有限个 $\mathbf 1_{I_i}$ 张成的空间。与命题 3.2 的估计同样，$\delta_j:=\|\mathcal K_j-\mathcal K\|_{H\to H}\le T\|K_j-K\|_\infty\to0$。

令 $B=\|A^{-1}\|$；该值有限，因为定理 3.4 对可逆的 $A$ 给出全空间的逆范数界。分解
$$
A_j=A\bigl(I-\lambda A^{-1}(\mathcal K_j-\mathcal K)\bigr)
$$
可见当 $\theta_j=|\lambda| B\delta_j<1$ 时，第二个因子有收敛的 Neumann 逆且逆范数不超过 $(1-\theta_j)^{-1}$。故 $\|A_j^{-1}\|\le B/(1-\theta_j)$。写 $u=A^{-1}f$、$u_j=A_j^{-1}f$，则
$$
u_j-u=A_j^{-1}(A-A_j)u,\qquad
\|u_j-u\|_2\le\frac{|\lambda|B\delta_j}{1-\theta_j}\|u\|_2\longrightarrow0.
$$
右端还可用 $\|u\|_2\le B\|f\|_2$ 改写为只含输入的界。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 写 $w=\mathcal Ku$。当 $t\le x$，核为 $t(1-x)$；当 $t\ge x$，核为 $x(1-t)$，故
$$
w(x)=(1-x)\int_0^x t u(t)\,dt+x\int_x^1(1-t)u(t)\,dt.
$$
对 $u\in L^2[0,1]$，两积分都是绝对连续函数。求导时两个来自移动积分端点的项互相抵消，得到
$$
w'(x)=-\int_0^x t u(t)\,dt+\int_x^1(1-t)u(t)\,dt,\qquad w''(x)=-u(x)
$$
最后一个等式几乎处处成立，并且 $w(0)=w(1)=0$。若 $\mathcal Ku=0$，连续代表 $w$ 处处为零，于是 $u=-w''=0$ 几乎处处，证得单射。

对 $u_n(x)=\sqrt2\sin(n\pi x)$，函数 $u_n/(n\pi)^2$ 也满足 $w''=-u_n$ 及两个零端点条件；差的二阶导数为零、端点也为零，故两函数相同。由 $\|u_n\|_2=1$，得到 $\|\mathcal Ku_n\|_2=(n\pi)^{-2}\to0$。若其值域上的逆有界，就应有某个常数 $D$ 使 $1=\|u_n\|_2\le D\|\mathcal Ku_n\|_2$ 对每个 $n$ 成立，矛盾。这只用到一列具体输入，没有用正弦系的完备性。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 齐次解的通量恒定，因此 $U(x)=x/\kappa$、$V(x)=(\ell-x)/\kappa$、$D=\ell/\kappa$。代入得
$$
G(x,t)=\frac{\min(x,t)(\ell-\max(x,t))}{\kappa\ell}.
$$
令 $f=1$，直接对 $-\kappa u''=1$ 积分并施加两端为零，得 $\mathcal G1(x)=x(\ell-x)/(2\kappa)$。由于 $G\ge0$，
$$
|(\mathcal Gf)(x)|\le \|f\|_\infty(\mathcal G1)(x)\le \|f\|_\infty\frac{\ell^2}{8\kappa}.
$$
取 $f=1$、$x=\ell/2$ 达到等号，所以算子范数恰为 $\ell^2/(8\kappa)$。若端点改为给定的 $A_0,A_\ell$，仿射函数 $L_0(x)=A_0+(A_\ell-A_0)x/\ell$ 已有这两个端点且 $LL_0=0$；于是解为 $L_0+\mathcal Gf$。相同的核只积分右端，不会自行改变边界值。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 这里 $R(x)=x/(1+x)$、$R_b=1/2$。令 $m=\min(x,t)$、$M=\max(x,t)$，则
$$
G(x,t)=\frac{m}{1+m}\,\frac{1-M}{1+M}.
$$
对 $f=1$，积分一次得 $pu'=c-x$。用
$$
\int_0^x\frac{t}{(1+t)^2}\,dt=\log(1+x)-\frac{x}{1+x}
$$
和左端值，得到 $u(x)=(c+1)x/(1+x)-\log(1+x)$。右端值要求 $c+1=2\log2$，故
$$
u(x)=2\log2\,\frac{x}{1+x}-\log(1+x).
$$
$u(0)=u(1)=0$，且 $(1+x)^2u'=2\log2-(1+x)$，导数为 $-1$。由定理 4.2，该解也正是 $\int_0^1G(x,t)\,dt$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 取 $U(x)=\sinh(\rho x)/\rho$、$V(x)=\sinh(\rho(\ell-x))/\rho$，它们满足两端的归一化初值，$D=\sinh(\rho\ell)/\rho$。设 $m=\min(x,t)$、$M=\max(x,t)$，得到
$$
G_\rho(x,t)=\frac{\sinh(\rho m)\sinh(\rho(\ell-M))}{\rho\sinh(\rho\ell)}.
$$
令 $\sigma(y)=\sinh y/y$（$y\ne0$），$\sigma(0)=1$。它在 $0$ 连续，因此
$$
G_\rho(x,t)=\frac{m(\ell-M)}{\ell}\frac{\sigma(\rho m)\sigma(\rho(\ell-M))}{\sigma(\rho\ell)}.
$$
三个 $\sigma$ 的自变量均属于 $[0,\rho\ell]$，因而都一致趋于 $1$，分母最终离零有界。第一个因子有界，与练习 4.1 的 $\kappa=1$ 的核相同，故所示收敛是整张正方形上的一致收敛，包括两支相交的对角线。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 定义
$$
w(x)=-\frac1\pi\int_0^x\sin(\pi(x-t))f(t)\,dt .
$$
求导得 $w'(x)=-\int_0^x\cos(\pi(x-t))f(t)\,dt$，再求导得 $w''=-f-\pi^2w$。$w(0)=w'(0)=0$，故所有满足左端条件的解是 $w(x)+c\sin(\pi x)$：两解之差满足齐次常微分方程，其余弦系数由左端条件消去。由于 $\sin(\pi)=0$，右端条件无法由选择 $c$ 来补救，并且
$$
w(1)=-\frac1\pi\int_0^1\sin(\pi t)f(t)\,dt.
$$
因此存在解的充要条件为 $\int_0^1 f(t)\sin(\pi t)\,dt=0$；满足时以上表达式允许任意 $c\in\mathbb R$。$f=1$ 时积分为 $2/\pi\ne0$，无解。这与 Fredholm 相容条件一致，但这里可以直接从端点值读出来。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 给任一连续右端 $f$，记 $u_i=\mathcal G_i f$、$h=q_2-q_1$。同一端点条件下，
$$
L_1(u_1-u_2)=f-(L_2u_2-hu_2)=hu_2 .
$$
由解的唯一性，$\mathcal G_1 f-\mathcal G_2 f=\mathcal G_1(h\,\mathcal G_2f)$。连续核和有限区间使两重积分绝对可积，交换积分后得到题给右端的积分算子。对每个固定 $x$，两侧核之差是关于 $t$ 的连续函数；取这个差本身为 $f$，得它平方的积分为零，所以核逐点相等。

若 $h\ge0$ 连续且不恒零，必有内部开区间使 $h>0$。由命题 4.3，第一个和第二个核在内部均正，对任意 $x,t\in(a,b)$，积分因此严格正。所以 $G_1(x,t)>G_2(x,t)$；在端点处两核为零。再用 $f\ge0$ 连续且不恒零，在内部取一段 $f>0$ 的区间积分，就有 $(\mathcal G_1f)(x)>(\mathcal G_2 f)(x)$ 对每个内部 $x$ 成立。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 对点 $0,1$，矩阵是 $\left(\begin{smallmatrix}0&1\\1&2\end{smallmatrix}\right)$，行列式为 $-1$。例如用系数 $(2,-1)$，二次型是 $-2<0$。连续输入也可直接见到同一失败：取 $f(x)=x-7/12$，有 $\int_0^1f=-1/12$、$\int_0^1xf=1/24$，所以
$$
\langle\mathcal K f,f\rangle
=2\left(\int_0^1f\right)\left(\int_0^1x f(x)\,dx\right)=-\frac1{144}.
$$
相反，$K_+(x,t)=(2x-1)(2t-1)$ 在 $x=0,t=1$ 处取 $-1$，但其二次型是 $\bigl(\int_0^1(2x-1)f(x)\,dx\bigr)^2\ge0$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 令 $h(x)=2x-1$，则 $\int_0^1h=0$、$\|h\|_2^2=1/3$。因此 $1$ 和 $\sqrt3 h$ 构成积分算子值域的一组标准正交基，分别有特征值 $2$ 和 $(3/4)(1/3)=1/4$。其正交补的特征值是 $0$，所以迹为 $2+1/4=9/4$，亦等于 $\int_0^1(2+\tfrac34h(x)^2)\,dx$。只保留首项后，算子余项在 $\sqrt3 h$ 的方向将向量乘以 $1/4$、其余方向消去，所以算子误差是 $1/4$。核余项是 $(3/4)h(x)h(t)$，其最大绝对值在 $(0,0)$ 可取到，为 $3/4$。在同一个截断下，两种误差并不相等。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 将关于 $t$ 的积分在 $t=x$ 处分开，得
$$
w(x)=\int_0^x t f(t)\,dt+x\int_x^1 f(t)\,dt,\qquad
w'(x)=\int_x^1f(t)\,dt .
$$
$f\in L^2$ 时，移动端点的两项在几乎处处求导中抵消，后一式连续且绝对连续，故 $w''=-f$ 几乎处处，端点条件也立即成立。分部积分的边界项由于 $w(0)=w'(1)=0$ 消失，给出 $\langle\mathcal K f,f\rangle=\int_0^1|w'|^2\ge0$。

若 $\mathcal K e=\lambda e$ 且 $\lambda>0$，先取其连续代表再用微分关系，得到 $-e''=\lambda^{-1}e$、$e(0)=e'(1)=0$。写 $e(x)=c\sin(\omega x)$，其中 $\omega=1/\sqrt\lambda>0$。非零解要求 $\cos\omega=0$，从而对 $n\ge1$
$$
\omega_n=(n-\tfrac12)\pi,\qquad
\lambda_n=\frac{1}{\omega_n^2},\qquad e_n(x)=\sqrt2\sin(\omega_n x).
$$
归一化用到 $\int_0^1\sin^2(\omega_n x)\,dx=1/2$。反过来，$\lambda_n e_n$ 满足以 $e_n$ 为右端的同一混合边值问题；任意两解之差为一次多项式，其左端值和右端导数为零，故差为零。这样已列出全部正特征值。由定理 5.3，
$$
\sum_{n=1}^\infty\frac{4}{\pi^2(2n-1)^2}=\int_0^1x\,dx=\frac12,
$$
故 $\sum_{n\ge1}(2n-1)^{-2}=\pi^2/8$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 若有无穷多个正特征值，因 $\lambda_j\to0$，后面所有 $|1-\alpha\lambda_j|$ 皆可统一下界为 $1/2$；前面剩有限个数，各非零，所以 $\delta>0$。若序列有限或为空，由定义亦得 $\delta>0$。在 $\ker\mathcal K$ 上两个算子 $\mathcal K,\mathcal K_N$ 为零；在 $e_j$ 上分别乘以 $\lambda_j$ 和 $\lambda_j\mathbf 1_{\{j\le N\}}$。由引理 5.2 的完备分解，有界的系数倒数定义出两个真正的逆（与原算子复合后沿每个分量是恒等）。

逆之差在零空间及前 $N$ 个方向为零，在每个余下方向乘以
$$
\frac{1}{1-\alpha\lambda_j}-1=\frac{\alpha\lambda_j}{1-\alpha\lambda_j}.
$$
其绝对值至多 $|\alpha|\lambda_{N+1}/\delta$。由正交分量的平方范数求和可知，这也是整个算子差的范数上界。余项没有时两逆相同，所以约定出的零上界有效。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 若 $\partial_xK_N(\cdot,t)$ 一致收敛，其极限 $v$ 必连续。对每个 $x\in[0,1]$，有限和光滑且 $K_N(0,t)=0$，所以
$$
K_N(x,t)=\int_0^x\partial_xK_N(s,t)\,ds .
$$
一致收敛允许积分取极限，由定理 5.3 的核值收敛得 $G(x,t)=\int_0^x v(s)\,ds$。右侧应为 $C^1$ 函数，但 $G(x,t)$ 在 $x<t$ 的斜率为 $1-t$、在 $x>t$ 的斜率为 $-t$，在内部的 $x=t$ 处相差 $1$。因此普通导数不可能在整个区间一致收敛。这不否定远离对角线的其他收敛方式。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 令 $e_1,e_2,e_3$ 为标准坐标向量。计算
$$
A^*A=\begin{pmatrix}4&4&0\\4&4&0\\0&0&1\end{pmatrix}.
$$
其正特征值 $8,1$ 的归一化方向为 $v_1=(e_1+e_2)/\sqrt2$ 与 $v_2=e_3$。于是 $\sigma_1=2\sqrt2$、$\sigma_2=1$，相应 $u_1=e_1$、$u_2=e_2$。核为 $\mathrm{span}\{e_1-e_2\}$。数据 $(4,3,0)$ 的最小范数原像为 $(4/(2\sqrt2))v_1+3v_2=(1,1,3)$；其他原像都是再加核中的向量。$(4,3,1)$ 含非零的 $e_3$ 数据分量，任何 $A(x)$ 的第三坐标都是零，故无原像。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 记小区间长度 $h=1/N$，左端为 $a$。在该区间内，$A_N f$ 已经累加了之前所有小区间的积分，故
$$
((V-A_N)f)(t)=\int_a^t f(s)\,ds .
$$
将 $L^2(a,a+h)$ 上的 $f$ 送到 $Uf(r)=\sqrt h\,f(a+hr)$，变量代换说明这是到 $L^2(0,1)$ 的等距同构，且 $U(\int_a^{\,\cdot} f)=hV(Uf)$。每一块的算子范数便为 $h\|V\|=2h/\pi$。将各块的误差范数平方相加，得整个算子范数不超过同一数。只在第一块放置经 $U^{-1}$ 传回的 $v_1$，其他块置零，块内达到等号，故整个范数也达到 $2/(\pi N)$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 因为 $(u_n)$ 标准正交且 $\sum_n n^{-2}<\infty$，$g$ 在 $L^2$ 中有定义。若它有原像，以式 (6.2) 检验的平方和为 $\sum_{n\ge1}(\omega_n/n)^2$。每项的平方根 $\pi(1-1/(2n))\ge\pi/2$，故级数发散。

用 $\int_{N+1}^\infty x^{-2}\,dx\le\sum_{n>N}n^{-2}\le\int_N^\infty x^{-2}\,dx$，得
$$
(N+1)^{-1/2}\le\|g-g_N\|\le N^{-1/2}.
$$
而 $g_N$ 的唯一原像为 $x_N=\sum_{n=1}^N (\omega_n/n)v_n$。因 $\pi/2\le\omega_n/n<\pi$，有 $(\pi/2)\sqrt N\le\|x_N\|<\pi\sqrt N$。数据越来越接近某个极限，不能推出原像也越来越接近一个有限量。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 对所有 $\alpha>0$，$t^\alpha=\int_0^t \alpha s^{\alpha-1}\,ds$，这里导数在 $L^1$ 中，故函数在 $[0,1]$ 绝对连续，且左端为零。但导数属于 $L^2$ 当且仅当 $2\alpha-2>-1$，即 $\alpha>1/2$。此时原像唯一，为 $f(s)=\alpha s^{\alpha-1}$，其范数为 $\alpha/\sqrt{2\alpha-1}$。在 $\alpha=1/2$ 时平方积分对数发散，在 $0<\alpha<1/2$ 时幂次积分发散。这两种情况下都没有另一个 $L^2$ 导数可作原像：绝对连续函数的导数几乎处处唯一。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 令 $Uf(s)=\sqrt L\,f(Ls)$。代换积分变量可得 $\|Uf\|_{L^2(0,1)}=\|f\|_{L^2(0,L)}$，且任意 $g\in L^2(0,1)$ 的原像为 $g(t/L)/\sqrt L$。对累计积分，直接计算 $UV_LU^{-1}=LV$。于是单位区间的每个右、左奇异函数经 $U^{-1}$ 传回后分别为
$$
v_n^{(L)}(t)=\sqrt{2/L}\cos(\omega_n t/L),\qquad
u_n^{(L)}(t)=\sqrt{2/L}\sin(\omega_n t/L).
$$
奇异值都乘以 $L$，即 $L/\omega_n$；最大的是 $2L/\pi$，故 $\|V_L\|=2L/\pi$。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 两边的归一化方向都是标准坐标。只保留第一项得到 $(2,0)$；保留两项须分别除以 $1,1/4$，得 $(2,2)$。Tikhonov 两个增益为
$$
\frac{1}{1+1/16}=\frac{16}{17},\qquad
\frac{1/4}{1/16+1/16}=2,
$$
故解为 $(32/17,1)$。第二坐标增加 $\delta$ 时，只留一项的结果不变；保留两项增加 $(0,4\delta)$；Tikhonov 增加 $(0,2\delta)$。这里 Tikhonov 确实减弱了噪声增益，但连原先的真实第二分量也一同缩小了。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 截断尾项范数平方是 $\sum_{n>N}n^{-3}$。单调积分比较给出
$$
\frac1{2(N+1)^2}\le \sum_{n>N}n^{-3}\le\frac1{2N^2}.
$$
取平方根即偏差界。第 $N$ 个奇异值的倒数为 $\omega_N=\pi(N-\tfrac12)\le\pi N$，所以由式 (7.1)，总误差至多 $\pi\delta N+1/(\sqrt2 N)$。所给 $N$ 满足 $\delta^{-1/2}\le N\le\delta^{-1/2}+1\le2\delta^{-1/2}$，其中最后一步用 $\delta\le1$。代入得不超过 $(2\pi+1/\sqrt2)\sqrt\delta$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 令 $F(\lambda)=\delta/(2\sqrt\lambda)+M\lambda$。其导数为 $M-(\delta/4)\lambda^{-3/2}$，随 $\lambda$ 由负变正且只过零一次；$F$ 在两端亦都趋于无穷。故 $\lambda=(\delta/(4M))^{2/3}$ 是唯一最小点。由极值等式可写第一项为 $2M\lambda$，所以最小界为
$$
3M\left(\frac{\delta}{4M}\right)^{2/3}
=3\,2^{-4/3}M^{1/3}\delta^{2/3}.
$$
这是最小化已知的统一上界，没有证明它使每份数据对应的真实误差最小。比如噪声只在 $\ker A^*$ 内，所有 $\lambda$ 都自动忽略它，真实误差不会包含该噪声增益项。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 此时 $x^\dagger=\sigma_k^{2\nu}v_k$、$y=\sigma_k^{2\nu+1}u_k$。式 (7.2) 得 $x_\lambda(y)=(\sigma_k^2/(\sigma_k^2+\lambda))x^\dagger$，所以偏差范数为
$$
\frac{\lambda\sigma_k^{2\nu}}{\sigma_k^2+\lambda}.
$$
除以 $\lambda$ 后趋于 $\sigma_k^{2\nu-2}>0$，但 $C\lambda^{\nu-1}\|w\|$ 趋于零。两边除以 $\lambda$ 即得矛盾；这说明即使真解只有一个谱方向、满足很强的源条件，普通 Tikhonov 仍有自身的线性偏差阶。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 因 $\sigma_1>q>0$ 且 $\sigma_j\to0$，最大的所求 $N$ 存在，满足 $\sigma_N\ge q>\sigma_{N+1}$。由式 (7.3) 与正交性，
$$
\|(I-P_N)x^\dagger\|^2=\sum_{j>N}\sigma_j^{4\nu}|\langle w,v_j\rangle|^2
\le M^2\sigma_{N+1}^{4\nu}\le M^2 q^{4\nu}.
$$
而噪声项不超过 $\delta/q$。把它们相加，并用 $\delta=Mq^{2\nu+1}$，得总误差不超过 $2Mq^{2\nu}=2M^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)}$。这个推导没有要求 $\nu\le1$；对于 $V$，式 (7.6) 给任意确定性反算相同幂次的最坏误差下界。因此截断法达到了这个类上可保证的幂次，普通 Tikhonov 的线性偏差限制不是整个逆问题的必然限制。

</div>


## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**8.1** 对常数，$A1=\int_0^x(x-t)^{-1/2}dt=2\sqrt x$。对 $f(t)=t$，令 $s=x-t$，得
$$
(Af)(x)=\int_0^x(x-s)s^{-1/2}\,ds
=2x\sqrt x-\frac23x^{3/2}=\frac43x^{3/2}.
$$
对 $f(t)=\sqrt t$，令 $t=x\sin^2\theta$，得 $2x\int_0^{\pi/2}\sin^2\theta\,d\theta=\pi x/2$。因此 $A^2 1=A(2\sqrt t)=\pi x$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**8.2** 由练习 8.1，$A(3t)=4x^{3/2}$。对 $t^{3/2}$，以 $t=x\sin^2\theta$ 代换得
$$
A(t^{3/2})(x)=2x^2\int_0^{\pi/2}\sin^4\theta\,d\theta=\frac{3\pi}{8}x^2,
$$
因为 $\sin^4\theta=(3-4\cos(2\theta)+\cos(4\theta))/8$。所以 $G(x)=4x^{3/2}-3\pi x^2/8$ 是 $Ag$ 的绝对连续代表，初值为零。按（8.3），唯一解为 $f(x)=6\sqrt x/\pi-3x/4$。代入练习 8.1 的两个变换，重新得到 $3x-x^{3/2}$。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**8.3** $Ag(x)=b\pi+2c\sqrt x$ 对 $x>0$ 成立，其中第一项来自两根号的积分。其绝对连续代表在零点取 $b\pi$，故恰在 $b=0$ 时有解，解为 $c/(\pi\sqrt x)$。如果只求导，不管 $b$ 是多少都会算出这一个 $f$；但 $Af$ 只等于常数 $c$，完全没有 $b/\sqrt x$ 那一项。漏掉的正是原函数的初值。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**8.4** 反转平方半径变量得 $g(x)=\tfrac43 x^{3/2}$。由 $A(t)=\tfrac43 x^{3/2}$ 和单射性，$f(t)=t$，所以 $\varrho(r)=R^2-r^2$。直接核对：记 $h=\sqrt{R^2-s^2}$，弦上积分为
$$
\int_{-h}^h (R^2-s^2-y^2)\,dy=2h^3-\frac23h^3=\frac43(R^2-s^2)^{3/2}.
$$

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**8.5** 取 $0<h<T$，$\|f_h\|_1=1$。由于 $f_h\ge0$，命题 8.2 证明中换序所得的第一个等式可以直接用在这里，故
$$
\|Af_h\|_1=\frac2h\int_0^h\sqrt{T-t}\,dt
=\frac4{3h}\big(T^{3/2}-(T-h)^{3/2}\big)
\longrightarrow2\sqrt T.
$$
配合上界得范数恰为 $2\sqrt T$。质量放在左端，能进入后续很长一段的积分，因子 $\sqrt{T-t}$ 接近其最大值；放在右端，这个因子接近零。前一例寻找最大增益，后一例说明没有统一的正下界，所以不矛盾。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**9.1** 由（9.3），
$$
I_{3/4}(x^3)=\frac{\Gamma(4)}{\Gamma(19/4)}x^{15/4},\qquad
I_{1/4}(x^{15/4})=\frac{\Gamma(19/4)}{\Gamma(5)}x^4.
$$
中间的 $\Gamma(19/4)$ 约掉，且 $\Gamma(5)=4\Gamma(4)$，故两次作用等于 $x^4/4=\int_0^x t^3\,dt$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**9.2** $q>0$ 时 $x^q$ 绝对连续，导数 $q x^{q-1}$ 可积。对它应用（9.3），得
$$
D^\alpha_{\mathrm C}(x^q)
=q\frac{\Gamma(q)}{\Gamma(q+1-\alpha)}x^{q-\alpha}
=\frac{\Gamma(q+1)}{\Gamma(q+1-\alpha)}x^{q-\alpha}.
$$
当 $q=0$，普通导数是零，不能从 $q>0$ 的式子直接代入。对 $7+\sqrt x$，常数导数为零，幂函数用 $\alpha=q=1/2$ 得 $\Gamma(3/2)/\Gamma(1)=\sqrt\pi/2$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**9.3** 抽出（9.6）的 $n=0,1$ 两项。余项在 $0<x\le T$ 的绝对值至多是
$$
|u_0| x^{2\alpha}\sum_{n=2}^\infty
\frac{|\mu|^n T^{(n-2)\alpha}}{\Gamma(n\alpha+1)},
$$
和式有限，由此得到题设展开。通常右差商等于 $x^{\alpha-1}\big(\mu u_0/\Gamma(\alpha+1)+O(x^\alpha)\big)$；因 $0<\alpha<1$ 且括号中的常数不为零，差商按该常数的符号发散，不存在有限右导数。这与整个闭区间上的绝对连续性不矛盾。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**9.4** 当 $\mu=0$，由命题 9.4 和（9.3），
$$
u(x)=u_0+I_\alpha b=u_0+\frac{b x^\alpha}{\Gamma(1+\alpha)}.
$$
其中 $I_\alpha b$ 绝对连续且在零点取零，故这确是满足初值的唯一解。若 $\mu\ne0$，令 $v=u+b/\mu$。常函数的 Caputo 导数是零，所以 $D^\alpha_{\mathrm C}v=\mu v$，而 $v(0)=u_0+b/\mu$。用定理 9.5 后减回常数得到
$$
u(x)=\big(u_0+b/\mu\big)E_\alpha(\mu x^\alpha)-b/\mu.
$$
平移是双向可逆的，故也给唯一性。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**9.5** 由定理 9.5 证明中的根值估计，幂级数及其逐项导数在每个有界实区间上一致绝对收敛（乘上 $n$ 不改变根值判别的极限）。故
$$
H'(z)=\sum_{n=0}^\infty\frac{(n+1)z^n}{\Gamma((n+3)/2)}
=2\sum_{n=0}^\infty\frac{z^n}{\Gamma((n+1)/2)}
=\frac2{\sqrt\pi}+2zH(z).
$$
第二步用 Gamma 递推，第三步单取 $n=0$ 再重排其余项。因 $H(0)=1$，将方程乘 $e^{-z^2}$ 后从零积分，得 $e^{-z^2}H(z)=1+(2/\sqrt\pi)\int_0^z e^{-s^2}\,ds$，即所求。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 在 $s\ne0$ 时直接积分，$\int_1^2 x^{s-1}\,dx=(2^s-1)/s$。积分区间不接触 $0$ 或无穷远，所以对任意 $s$ 都绝对收敛。$s=0$ 时积分为 $\int_1^2 dx/x=\log2$，恰是表达式在 $s=0$ 的极限。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** $u=ax$ 给出
$$
\int_0^\infty x^{s+k-1}e^{-ax}\,dx
=a^{-s-k}\int_0^\infty u^{s+k-1}e^{-u}\,du
=a^{-s-k}\Gamma(s+k).
$$
无穷远处指数降得足够快，零附近绝对值和 $x^{\operatorname{Re}s+k-1}$ 同阶，故绝对收敛恰需 $\operatorname{Re}s>-k$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 已知 $f*_M f$ 为 $-\log y$ 乘 $\mathbf 1_{(0,1)}(y)$，所以在 $0<x<1$ 时卷积为
$$
\int_x^1(-\log y)\,\frac{dy}{y}=\tfrac12(\log x)^2,
$$
在 $x\ge1$ 时为零。变换按卷积规则应是 $s^{-3}$；直接令 $x=e^{-u}$ 也得到 $\frac12\int_0^\infty u^2e^{-su}\,du=s^{-3}$，其中 $\operatorname{Re}s>0$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** $Mf(s)=\Gamma(s)$，$xf'=-xe^{-x}$ 的变换为 $-\Gamma(s+1)$。若 $\operatorname{Re}s>0$，零端 $x^se^{-x}$ 的模趋零，无穷端也因指数衰减趋零；两个积分都绝对收敛。式 (10.6) 给 $-\Gamma(s+1)=-s\Gamma(s)$，即所求关系。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 左边为 $\int_0^1x^{2c-1}\,dx=1/(2c)$。右边把变换读数 $1/(c+i\tau)$ 的模平方代入，得到 $(2\pi)^{-1}\int_{\mathbb R}(c^2+\tau^2)^{-1}\,d\tau=1/(2c)$，积分可由 $\arctan(\tau/c)$ 求。读数本身的绝对值却是 $(c^2+\tau^2)^{-1/2}$，大频率时同阶于 $1/|\tau|$，不绝对可积，因此 (10.2) 的那组充分条件没有满足。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** $z=0$ 时角积分恒为 $1$，故 $J_0(0)=1$。一次导数在零处为 $-i$ 乘余弦平均，等于 $0$。二次导数为 $-\cos^2\theta$ 的平均，等于 $-1/2$。因此 Taylor 式开头是 $1-z^2/4+O(z^4)$，与 (11.2) 在 $m=0,1$ 的系数相同。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 第一次变换给 $(2a)^{-1}e^{-b\rho^2}$，其中 $b=1/(4a)$。第二次给 $(2a)^{-1}(2b)^{-1}e^{-r^2/(4b)}$。由于 $(2a)(2b)=1$ 且 $1/(4b)=a$，恰得 $e^{-ar^2}$，没有额外常数。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 在有限区间 $0\le r\le R$，$J_0(r\rho)=1-r^2\rho^2/4+O(\rho^4)$ 的余项一致。乘 $r$ 积分，常数项为 $R^2/2$，二次项为 $-(\rho^2/4)(R^4/4)=-R^4\rho^2/16$。因此结果是 $R^2/2-R^4\rho^2/16+O(\rho^4)$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 两份径向变换的积再乘 $2\pi$，得
$$
\mathcal H_0w(\rho)=\frac{\pi}{2ab}\exp\!\left(-\frac{a+b}{4ab}\rho^2\right).
$$
令 $d=(a+b)/(4ab)$，再用一次高斯变换及自逆性，$w(r)=\frac{\pi}{2ab}\frac1{2d}e^{-r^2/(4d)}=\frac{\pi}{a+b}\exp[-ab r^2/(a+b)]$。这是平面上以原点为中心的径向卷积值，不是一维半径上的普通卷积。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 在 (11.4) 取 $a=1/(4\kappa t)$ 再乘热核的前系数，得 $\mathcal H_0g_t(\rho)=(2\pi)^{-1}e^{-\kappa t\rho^2}$。总平面质量是 $2\pi\mathcal H_0g_t(0)=1$。若和径向剖面 $u$ 的平面函数卷积，变换公式还乘 $2\pi$，恰消掉前因子，乘子最终为 $e^{-\kappa t\rho^2}$。

</div>


## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 变换分别为 $1/s,1/s^2,2/s^3$，求 $n$ 阶导数再乘（12.1）的系数，得到
$$
1,\qquad\frac{n+1}{\lambda_n}=t(1+1/n),\qquad
\frac{(n+1)(n+2)}{\lambda_n^2}=t^2(1+1/n)(1+2/n).
$$
第一项是核的总质量，第二项为 $\mathbb E U_n$，第三项为 $\operatorname{Var}(U_n)+(\mathbb E U_n)^2$。常数能精确恢复，一次和二次函数在有限 $n$ 下有偏差，但极限恰为 $t,t^2$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 写 $c=bt$。当 $n$ 足够大时，
$$
\log\frac{\mathcal P_n[F](t)}{e^c}
=-(n+1)\log(1-c/n)-c
=\frac{c+c^2/2}{n}+O(n^{-2}).
$$
取指数后，相对偏差为 $(c+c^2/2)/n+O(n^{-2})$。若该一阶系数为零，只能说偏差降到更高阶，不能据此认定有限阶已精确。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 固定 $\lambda$ 下该核仍是概率密度，但均值 $\mu_n=(n+1)/\lambda$ 趋于无穷，方差为 $(n+1)/\lambda^2$。若函数支撑在 $[0,R]$ 内，当 $\mu_n>R$ 时，
$$
|\mathbb E f(U_n)|\le \|f\|_\infty\mathbb P(U_n\le R)
\le \|f\|_\infty\frac{(n+1)/\lambda^2}{((n+1)/\lambda-R)^2}\longrightarrow0.
$$
这用的是 Chebyshev 不等式：落在 $R$ 以下，离均值至少 $\mu_n-R$。所以核归一化并不能把质量留在所选时刻；原算法的 $\lambda_n=n/t$ 正是为抵消高阶导数造成的峰位置右移。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 在 $|U_n-t|<\delta$ 时，积分误差不超过 $B\mathbb E|U_n-t|\le Bt\sqrt{n+2}/n$。在远处用上界 $2M$，再用 Markov 不等式控制 $(U_n-t)^2$，与（12.2）合并得
$$
|\mathcal P_n[F](t)-f(t)|
\le Bt\frac{\sqrt{n+2}}{n}+\frac{2Mt^2(n+2)}{\delta^2 n^2}.
$$
固定 $t,\delta$ 后，第一项是 $O(n^{-1/2})$，第二项是 $O(n^{-1})$，所以局部的 Lipschitz 条件已足以给出所求误差阶。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 换元得到
$$
0=F(N+j)=\int_0^1 v^j g(v)\,dv,\qquad g(v)=v^{N-1}f(-\log v).
$$
$g\in L^1(0,1)$，因 $|g(v)|\le M v^{N-1-a}$ 且 $N>a$。由线性，$g$ 与每个多项式配对为零；用 Weierstrass 定理一致逼近任意连续测试函数 $h$，误差由 $\|g\|_1$ 乘一致误差控制，故 $\int_0^1 gh=0$ 对所有连续的 $h$ 成立。$g$ 在 $(0,1]$ 连续，若在某点非零，乘一个模为一的常数可令其实部在附近为正，再取支撑在该处、非负且不恒零的连续测试函数，就得到非零的实部配对，矛盾。于是 $g=0$ 于 $(0,1]$，换回 $u$ 得 $f\equiv0$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 令 $x=\eta y$，则 $\int_{\mathbb R}P_\eta(x)dx=\pi^{-1}\int_{\mathbb R}(1+y^2)^{-1}dy=1$；偶性使两半轴各占 $1/2$。对 $|x|\ge\delta$ 用 $P_\eta(x)\le \eta/(\pi x^2)$，两边尾部合计至多 $(2\eta/\pi)\int_\delta^\infty x^{-2}dx=2\eta/(\pi\delta)$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 对 $\operatorname{Re}z>0$，$\int_b^\infty e^{-zt}dt=e^{-bz}/z$，正是从 $b$ 开启的常值一信号的变换。零延拓后，$t<b$ 取零，$t>b$ 取一；$t=b$ 的单侧极限是零与一，故（13.4）给 $1/2$，与该孤立点原本的取值无关。竖线数据模为 $e^{-b\sigma}/\sqrt{\sigma^2+\omega^2}$，无穷远处与 $1/|\omega|$ 同阶，故不是 $L^1$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 若 $\alpha\ne\beta$，
$$
F(z)=\frac1{\beta-\alpha}\left(\frac1{z+\alpha}-\frac1{z+\beta}\right).
$$
由两个正向积分可核对原函数在 $t\ge0$ 是 $(e^{-\alpha t}-e^{-\beta t})/(\beta-\alpha)$。若 $\alpha=\beta$，$1/(z+\alpha)^2$ 是 $t e^{-\alpha t}$ 的变换（分部积分即可验证）。两者都作零延拓，并在零点连续。取 $\sigma>0$ 时，两分母沿竖线都不为零，其乘积的倒数连续且在无穷远处为 $O(|\omega|^{-2})$，故竖线数据绝对可积，可以直接使用（13.5）。令 $\beta\to\alpha$，差商趋于 $t e^{-\alpha t}$，与重根情形一致。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** $h',h''$ 可积，故 $h,h'$ 在无穷远有有限极限；再用 $h,h'$ 本身可积，知两个极限均为零。对 $\omega\ne0$ 分部积分两次：
$$
F(\sigma+i\omega)=
\frac{h(0)}{i\omega}+\frac{h'(0)}{(i\omega)^2}
+\frac{1}{(i\omega)^2}\int_0^\infty e^{-i\omega t}h''(t)\,dt .
$$
最后两项合为 $O(|\omega|^{-2})$；零附近则由 $\|h\|_1$ 一致控制。若 $h(0)=0$，由此绝对可积；否则大 $|\omega|$ 时模不小于 $|h(0)|/(2|\omega|)$，故发散。这个第一边界项记录的正是零延拓处的跳跃。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 由（13.3）、核总质量一与 Fubini 的绝对估计，
$$
\|P_\eta*g_\sigma-g_\sigma\|_1
\le\int_{\mathbb R}P_\eta(x)\,\|g_\sigma(\cdot-x)-g_\sigma\|_1\,dx.
$$
$L^1$ 平移连续：先对连续紧支撑函数以一致连续性和共同有界支撑验证，再用这类函数在 $L^1$ 中稠密及平移保范数推广。因而当 $|x|<\delta$ 且 $\delta$ 充分小时，内层范数一致小。外部用 $2\|g_\sigma\|_1$ 控制内层范数，再用练习 13.1 的尾质量估计；让 $\eta\downarrow0$，外部贡献趋零。这样得到加权 $L^1$ 恢复，不需要逐点的单侧极限。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 写 $Uc=cx$、$Vf=\int_0^1 yf(y)\,dy$，则 $VU=\int_0^1 y^2\,dy=1/3$，而 $Vg=1/2$。令 $c=Vf$，方程 $(1-1/3)c=1/2$ 给 $c=3/4$，故 $f(x)=1+3x/4$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 在相邻节点 $z,z+h$ 间，$x^2-I_h(x^2)=(x-z)(x-z-h)$，绝对值最大为 $h^2/4$，在中点取得。积分算子差应用于 $f$ 时，是该乘子乘 $\int_0^1 y f(y)\,dy$；后者的算子范数为 $1/2$，由 $f=1$ 取得。因此两者相乘给精确值 $h^2/8$。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 端点插值给 $K_h$ 的核 $xy$，故 $R_hg=g+(3/2)x\int_0^1 yg(y)\,dy$。所以 $\|R_h\|\le1+3/4=7/4$，取 $g=1$ 在 $x=1$ 达到。由上题 $\varepsilon_h=1/8$，故 $q=7/32$，证书有效。近似解为 $1+3x/4$；对原核用 $Uc=cx^2$，矩阵是 $\int_0^1 y^3\,dy=1/4$，得真解 $1+2x^2/3$。差在 $[0,1]$ 非负，最大值在 $x=9/16$，为 $27/128$；(14.2) 的上界为 $(7/25)(7/4)=49/100$，较宽但确实覆盖真误差。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 令 $\lambda=1,K_h=0,K=1$，均看成标量乘法，则 $I-\lambda K_h=1$ 可逆，$M_h=1$，$\varepsilon_h=1$，所以 $q=1$。但 $I-\lambda K=0$ 不可逆，级数不能在等号处据此收敛。此例只是说统一保证在 $q=1$ 失效，不是每个等号例都奇异。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** $B=\begin{pmatrix}1&1\\1/2&1/2\end{pmatrix}$，行相关、迹为 $3/2$，故特征值为 $0,3/2$；只在 $\lambda=2/3$ 时逆不存在。给定 $g=2x$，有 $Vg=(1,2/3)$。令 $c_1+c_2=s$，矩阵方程把两行相加后给 $(1-3\lambda/2)s=5/3$，在 $\lambda=1/2$ 时 $s=20/3$。因此 $f=g+\lambda Uc=2x+10/3$。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 这里 $u=1,\ell(f)=\int_0^1 f$，$\sigma=1$，$K_Y=0$。第一右端积分为 $3/2\ne0$，所以 $\lambda=1$ 时无解；第二右端积分为零，且在 $Y$ 上方程就是恒等式，故全部解是 $f=x-1/2+c$、$c\in\mathbb C$。任一这样的 $f$ 都满足 $f-\int_0^1f=x-1/2$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 代入 (15.1)，因为 $\ell(u)=1$，得到 $f(\lambda)=u+(I_Y-\lambda K_Y)^{-1}h$。因此极限为 $u+S_0h$，其中 $S_0=(I_Y-K_Y/2)^{-1}$。共振点的右端是 $h$，所有解形如 $S_0h+cu$；极限只选择了 $c=1$，不是该点的唯一解。特别地，先把右端固定为 $h$ 再取极限会得到 $c=0$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** $Y$ 上的解就是 $h$，二维分量为
$$
\frac{au+bv}{1-\lambda}+\frac{\lambda b u}{(1-\lambda)^2}.
$$
若 $b\ne0$，把它乘 $(1-\lambda)^2$ 后极限是 $bu\ne0$，所以是二阶极点。若 $b=0$、$a\ne0$，剩一阶极点。若 $a=b=0$，解只有 $h$，没有极点。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 在 $\lambda=1$，$(I-K)u=0$、$(I-K)v=-u$，而 $I-K$ 限制到 $Y$ 为恒等。于是右端 $u$ 的解为 $-v+cu$；右端 $v$ 不在值域，无解；右端 $u+h$ 的解是 $-v+h+cu$，其中 $c$ 任意。每个答案由两块上的方程独立确定。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 在两个参数逆均存在时，
$$
f_\varepsilon-f
 =\left(\frac1{1-(\sigma+\varepsilon)\lambda}-\frac1{1-\sigma\lambda}\right)u
 =\frac{\lambda\varepsilon}{(1-(\sigma+\varepsilon)\lambda)(1-\sigma\lambda)}u .
$$
记 $d=|1-\lambda\sigma|>0$。题给范围使第一个分母的模在 $[d/2,3d/2]$，所以误差范数介于 $2|\lambda\varepsilon|\|u\|/(3d^2)$ 与 $2|\lambda\varepsilon|\|u\|/d^2$。在小扰动仍不到新极点的前提下，这给出随原共振距离平方倒数的放大。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解答 16.1。** 对 $\|f\|_\infty\le1$，逐点 $|Kf(x)|\le(K1)(x)$；用 $f=1$、$x=1/2$ 取得上界。所以 $\|K\|=2^\alpha/\beta$。若 $|\lambda|2^\alpha/\beta<1$，由 Neumann 级数逆存在且
$$
\|(I-\lambda K)^{-1}\|\le(1-|\lambda|2^\alpha/\beta)^{-1}.
$$
这个条件只是充分条件，条件失败不能据此断定算子奇异。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解答 16.2。** 在 $x=0$ 只舍去 $y\in[0,\varepsilon]$ 上的峰顶差，积分为
$\int_0^\varepsilon(y^{-\alpha}-\varepsilon^{-\alpha})\,dy=(\alpha/\beta)\varepsilon^\beta$。在 $x=1/2$ 两侧长度都为 $\varepsilon$，相同差再算一次，故得 $2(\alpha/\beta)\varepsilon^\beta$。边界少的是一侧积分，并不是奇点的幂次有所变化。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解答 16.3。** 先把 $y$ 写为 $x+(y-x)$。首项给 $x K1(x)$，后一项对 $y>x$ 是 $(y-x)^{1-\alpha}$，对 $y<x$ 是 $-(x-y)^{1-\alpha}$。因此
$$
Kf(x)=x K1(x)+\frac{(1-x)^{\beta+1}-x^{\beta+1}}{\beta+1}.
$$
交换 $x$ 与 $1-x$，后项变号，$K1$ 值不变，故两式之和为 $K1(x)$。也可在 $Kf(1-x)$ 的积分中用 $y\mapsto1-y$，平方根等距离因子保持，线性输入改成 $1-y$，得到同一结论。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解答 16.4。** 输出为 $x^\gamma(x^\beta+(1-x)^\beta)/\beta$，在 $x=0$ 为零，且被 $x^\gamma$ 除后的极限为 $1/\beta$。若 $\nu>\gamma$，除以 $x^\nu$ 后趋于无穷，所以无这样的 Hölder 上界。定理证明中的第二项来自首变量系数变化；在本例首变量只有 $\gamma$ 阶，不能把它当成 $O(|x-x'|^\beta)$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解答 16.5。** 将方程写为 $u=g+\lambda Ku$，取 $\delta=\min(\beta,\theta)$。$g$ 的 $\delta$-Hölder 半范数至多 $[g]_{C^\theta}$，因为区间长度为 $1$。定理 16.3 给
$$
[u]_{C^\delta}\le [g]_{C^\theta}
+|\lambda|\frac{A\,2^{1+\alpha}+L_x\,2^\alpha}{\beta}\|u\|_\infty.
$$
若满足给定 Neumann 条件，则 $\|u\|_\infty\le \|g\|_\infty/(1-|\lambda|A\,2^\alpha/\beta)$，代入即为所求显式界。若只知有解而未证逆范数有限，前一个含 $\|u\|_\infty$ 的平滑性判断仍成立。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解答 17.1。** 当 $x<l$，积分为 $((r-x)^\beta-(l-x)^\beta)/\beta$；当 $l\le x\le r$，从奇点两侧得到 $((x-l)^\beta+(r-x)^\beta)/\beta$；当 $x>r$，积分为 $((x-l)^\beta-(x-r)^\beta)/\beta$。左右端点相邻公式均给 $(r-l)^\beta/\beta$，因此连续。中间段直接积分掉对角处的幂可能无穷，而没有规定任何单点代替这条积分。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解答 17.2。** 对每格 $J_j$，两版使用的代表值 $c_j$ 均满足 $|c_j|\le\|f\|_\infty$。该格贡献之差的模不超过
$|c_j|\int_{J_j}L_y h |x-y|^{-\alpha}dy$。相加、取最大再用上一章的质量界得到 $L_y h\,2^\alpha/\beta$。若 $\alpha=1/2$，额外项为 $O(h)$，比定理 17.3 的一般 $O(h^{1/2})$ 更小，不改变该阶。只有当考虑更精细的误差率时，是否冻结 $a$ 才可能改变结论。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解答 17.3。** 从例中公式直接得到：节点方案在 $0$ 处为 $1+(1/2)/(1-\sqrt2/2)$，在 $1/2$ 处为 $1/(1-\sqrt2/2)$；格平均方案在 $0$ 处为 $5/2$，在 $1/2$ 处为 $1+3\sqrt2/2$。两种方案都不恒定，因为 $b(0)\ne b(1/2)$。有限矩阵决定的是代表值，而不是把输出截成一个常量；重建仍用依赖于 $x$ 的格权重。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解答 17.4。** 将 $q=|\lambda|M_h\varepsilon_h=3/8$ 代入第十四章的证书。原逆范数至多 $M_h/(1-q)=24/5$，真误差至多 $(q/(1-q))\|u_h\|_\infty=(3/5)\|u_h\|_\infty$。若只能证到 $q=1$，Neumann 证书没有通过；既无法据此保证可逆，也无法据此宣称不可逆。可以细化网格、改进范数上界，或用其他独立稳定性信息判断。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解答 17.5。** 节点与平均都保持常数，故 $KP_h1=KQ_h1=K1$。但方程以 $g=1$ 为输入，未知解 $u=1+\lambda Ku$ 一般并非常数，两个算子在这个未知函数上的差还需另估。若 $K1=c\,1$，且原方程与当前两个近似方程都可逆、$1-\lambda c\ne0$，则 $u=(1-\lambda c)^{-1}1$ 同时满足三条方程，由唯一性它们的解相同。通常的纯奇异核在区间上就有 $K1$ 随位置变化，不能默认此条件。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 只有第 $k$ 个 Fourier 系数为一。若 $k>0$，$C_+f=f,C_-f=0,Hf=-if$；若 $k<0$，$C_+f=0,C_-f=-f,Hf=if$；若 $k=0$，$C_+f=1,C_-f=0,Hf=0$。每种情况 $C_+-C_-=f$。特别是外支是严格负频投影的负值，而不是负频投影本身；零频全分给内支。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** $H(\cos\theta)=\sin\theta$、$H(\sin 2\theta)=-\cos 2\theta$，由正负频分别乘 $-i,i$ 得到。因此 $Hf=2\sin\theta+4\cos 2\theta$。写 $\zeta=e^{i\theta}$，原函数为 $3+\zeta+\zeta^{-1}+2i\zeta^2-2i\zeta^{-2}$。用 (18.1) 得
$$
Cf(z)=
\begin{cases}
3+z+2iz^2,& |z|<1,\\
-z^{-1}+2iz^{-2},& |z|>1.
\end{cases}
$$
将这两项在边界相减，恰收回五个 Fourier 模。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 内积取 $\langle f,g\rangle=\int f\overline g\,d\theta/(2\pi)$。乘子 $m_k=-i\,\operatorname{sgn}k$ 为纯虚，故共轭乘子为 $-m_k$，由 Parseval 得 $H^*=-H$。在 $k\ne0$，$m_k^2=-1$，而零模为零，故 $H^2 f=-f+\widehat f(0)$。同样，$\|Hf\|_2^2=\sum_{k\ne0}|\widehat f(k)|^2=\|f\|_2^2-|\widehat f(0)|^2$，所以恰在零均值函数上保持范数。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 因 $f(-t)$ 在 $-\pi<t<0$ 为一而另半圆为零，$P_r$ 偶且归一，所以 $P_r*f(0)=1/2$。$Q_r$ 奇，且 $Q_r(t)=\partial_t\log(1-2r\cos t+r^2)$，故
$$
Q_r*f(0)=-\frac1{2\pi}\int_0^\pi Q_r(t)\,dt
=-\frac1\pi\log\frac{1+r}{1-r}.
$$
后者趋于 $-\infty$。两侧 Cauchy 值由 (18.2) 可用同一发散的虚部读出，因此都没有有限径向值。公式 (18.2) 本来对 $L^1$ 也成立，但其在这一点的极限不能用 Hölder 情形的奇核抵消论证。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 令 $\zeta=a+R\eta,z=a+Rw$。则 $d\zeta=R\,d\eta$，分母 $\zeta-z=R(\eta-w)$，两个 $R$ 抵消，Cauchy 变换恰成单位圆上密度 $\widetilde g(\eta)=g(a+R\eta)$ 的同一积分；角变量和方向保持不变。两侧 Plemelj 跳跃在单位圆为 $\widetilde g$，换回就是 $g$，无额外尺度。$z\to\infty$ 当且仅当 $w\to\infty$，故外支归零仍写作 $\widetilde F_-(\infty)=0$。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** 由频率切割，$F_+(z)=z^2+2$、$F_-(z)=3/z$。外支在无穷远为零，边界差为 $\zeta^2+2-3\zeta^{-1}$。若不固定外支在无穷远的值，可对两支同时添加任意常数。反过来，两个解之差有共同的边界值；一侧只含非负频，另一侧只含非正频（现在允许零频）。因此共同边界值只能是常数，所增自由度恰为这一常数。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 取绕数零时的实对数 $g=(a/2)(\zeta+\zeta^{-1})$，其 Cauchy 内外支分别为 $az/2$、$-a/(2z)$。所以 $F_+(z)=e^{az/2}$、$F_-(z)=e^{-a/(2z)}$。外支归一为一，在边界取比即为 $e^{a(\zeta+\zeta^{-1})/2}$，即所需 $G$。两支是解析函数的指数且连续边界值也为指数，故在各闭域无零点；由定理 19.2 绕数零时唯一。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 在边界，
$$
G(\zeta)=\zeta\exp\!\left[\log(1-\alpha\zeta^{-1})-\log(1-\overline\alpha\zeta)\right].
$$
两条对数都由 $\log(1-u)=-\sum_{j\ge1}u^j/j$ 在 $|u|\le|\alpha|<1$ 一致收敛定义，给真正的周期连续对数，因此绕数来自 $\zeta$，为 $1$。Cauchy 内支只留下 $-\log(1-\overline\alpha z)$，外支把负频再取负，得到 $-\log(1-\alpha/z)$。指数因子分别为 $(1-\overline\alpha z)^{-1}$、$(1-\alpha/z)^{-1}$。由定理 19.2，取首一次多项式 $z+c$，所有归一解为
$$
F_+(z)=\frac{z+c}{1-\overline\alpha z},\qquad F_-(z)=\frac{z+c}{z-\alpha}.
$$
取 $c=-\alpha$ 时外支为一，内支为给定有理函数的圆内延拓。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** 归一外支只能含零模一与严格负频。乘 $\zeta^{-2}$ 后，第 $-2$ 模恰是原来的零模一，但任何合法内支的第 $-2$ 模都为零，矛盾。若允许无穷远为二阶极点，取 $F_-=z^2,F_+=1$，在圆周有 $1=\zeta^{-2}\zeta^2$。它的外支在无穷远不是解析且不等于一，违反原先的假设，不反驳原问题无解。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 因 $g$ 实值，$\widehat g(-k)=\overline{\widehat g(k)}$，且 $c_0=\widehat g(0)$ 实。取 $|z|>1$，由 (18.1)，
$$
\overline{Cg(1/\overline z)}
=c_0+\sum_{k\ge1}\widehat g(-k)z^{-k}
=c_0-Cg(z).
$$
这里左边读圆内 Cauchy 支，右边的 $Cg(z)$ 读圆外支。取指数即得 $\Phi_-(z)\overline{\Phi_+(1/\overline z)}=e^{c_0}$。除非 $c_0=0$，这个常数不是一；例如 $G$ 是正的常数 $c$ 时，因子是 $\Phi_+=c$、$\Phi_-=1$，乘积为 $c$。

</div>


## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**习题 20.1 解。** 在 $m=-2$ 时，缺失负频是 $-2,-1$；原数据的 $-1$ 系数为二，故无解。删掉那一项后，两份缺失系数都为零，且没有重叠自由度。由 $u_+=P_+h$ 和 $u_-=-\zeta^2P_-h$ 得 $u_+=\zeta^2$、$u_-=-\zeta^{-1}$。代入得 $\zeta^2-\zeta^{-2}(-\zeta^{-1})=\zeta^2+\zeta^{-3}$，与删项后的数据一致。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**习题 20.2 解。** 此时重叠频带为 $0,1$，取 $p=A+B\zeta$。全部解是
$$
u_+=2+A+B\zeta,\qquad
u_-=A\zeta^{-2}+B\zeta^{-1}-\zeta^{-3}.
$$
外支只有严格负频，故在无穷远消失。相减 $u_+-\zeta^2u_-$ 后自由的两项抵消，余下 $2+\zeta^{-1}$，验证可解且这两项确是任意的。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**习题 20.3 解。** 底行 $n=2$ 无缺失负频，允许 $p=p_0+p_1\zeta$。顶行缺 $-2,-1$ 两项。若 $\beta=1$，$\beta\zeta^{-2}p=p_0\zeta^{-2}+p_1\zeta^{-1}$，故 $\mathcal C$ 是二阶恒等矩阵，所有数据可解且唯一。若 $\beta=\zeta$，同一式变为 $p_0\zeta^{-1}+p_1$，所以在 $(-2,-1)$ 排列下 $\mathcal C(p_0,p_1)=(0,p_0)$。又 $\beta w_-^0=-\zeta^{-1}P_-h_2$ 的 $-2$ 系数为 $-\widehat h_2(-1)$、$-1$ 系数为零。此时可解当且仅当 $\widehat h_1(-2)=\widehat h_2(-1)$；若可解，$p_0=-\widehat h_1(-1)$，而 $p_1$ 自由，所以不唯一。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**习题 20.4 解。** 底行 $n=-1$ 缺少的唯一频率是 $-1$，故需要 $\widehat h_2(-1)=0$，在这个条件下 $w_\pm$ 被唯一确定。顶行 $m=1$ 没有频率缺口，对 $h_1+\beta w_-$ 总可解，还有一个自由常数。齐次时底行两支都是零，故顶行只剩 $v_+=A,v_-=A\zeta^{-1}$，核一维。$\beta$ 仅出现在顶行，从未进入底行方程，所以不能补偿底行本身缺失的 $-1$ 模。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**习题 20.5 解。** 此处唯一的有限约束矩阵条目是 $\widehat\beta(0)=0$，所以底行的自由常数不会产生顶行所需的 $-1$ 模。直接取 $w_+=1$、$w_-=\zeta^{-1}$；此时 $\beta w_-=1+\zeta^{-2}$。再取 $v_+=1$、$v_-=-\zeta^{-1}$，便有 $v_+-\zeta^{-1}v_--\beta w_-=0$，底行也满足 $w_+-\zeta w_-=0$。所有外支都在无穷远消失，确是一份非零齐次解。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**习题 21.1 解。** 两个矩阵行列式都是一，所以
$$
F_+^{-1}=\begin{pmatrix}\zeta&-c\\c^{-1}&0\end{pmatrix},
\qquad
F_-^{-1}=\begin{pmatrix}1&0\\c^{-1}\zeta^{-1}&1\end{pmatrix}.
$$
$F_+$ 与逆的各项均为 $\zeta$ 的多项式，在闭盘有界解析；$F_-$ 与逆的各项均为 $\zeta^{-1}$ 的多项式，在闭外域有界、在无穷远解析，且 $F_-$ 的常数项是单位矩阵。代入 $G_cF_-$ 可直接得 $F_+$，故这是合法的规范分解。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**习题 21.2 解。** $\eta=1$，$P_-h_2=2\zeta^{-1}$，公式给
$$
w_+=-c^{-1},\quad
w_-=-c^{-1}\zeta^{-1}-2\zeta^{-2},\quad
v_+=0,\quad v_-=2c\zeta^{-1}.
$$
底行 $w_+-\zeta w_-=2\zeta^{-1}$。顶行 $v_+-\zeta^{-1}v_--c w_-= -2c\zeta^{-2}+\zeta^{-1}+2c\zeta^{-2}=\zeta^{-1}$。随 $c\to0$，内支 $w_+$ 的常数系数、外支 $w_-$ 的 $-1$ 系数都为 $-c^{-1}$ 而发散；产生这个发散的是顶行的缺失频率。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**习题 21.3 解。** 只要将原分解的 $\zeta$ 与 $\zeta^{-1}$ 换成 $\zeta^m$ 与 $\zeta^{-m}$，即
$$
F_-=\begin{pmatrix}1&0\\-c^{-1}\zeta^{-m}&1\end{pmatrix},\qquad
F_+=\begin{pmatrix}0&c\\-c^{-1}&\zeta^m\end{pmatrix}.
$$
直接算得 $G_{c,m}F_-=F_+$，行列式均为一，逆和原矩阵在对应解析侧都有界，故是规范分解。若 $c=0$，矩阵就是对角幂 $(\zeta^{-m},\zeta^m)$。外支消失规范下，第二个分量留下 $m$ 个自由系数，第一个分量缺失 $m$ 个负频，故核和可解余维均为 $m$。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**习题 21.4 解。** $M\epsilon\le5/10=1/2<1$，所以可逆性保留，而且 (21.7) 给 $\|L_{G+\Delta G}^{-1}\|\le5/(1-1/2)=10$。式（21.8）给 $\|\tilde u-u\|_X\le(1/2)/(1-1/2)\|u\|_X=\|u\|_X$，当 $u\ne0$ 时相对改动不超过一；若 $u=0$，则数据为零，两解均为零。这些数字是从已知误差上界给出的最坏情形保证，不意味着任何实际改动都达到它们。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**习题 21.5 解。** 常值矩阵不会混合不同 Fourier 指标，所以取正负频得到 $u_+=P_+h$、$u_-=-G^{-1}P_-h$。两解的范数之和不超过 $\|P_+h\|_2+\|G^{-1}\|\|P_-h\|_2$。因两份数据正交，Cauchy–Schwarz 将其上控为 $(1+\|G^{-1}\|^2)^{1/2}\|h\|_2$。若 $h$ 只有负频，内支为零，输出正是 $-G^{-1}h$；取 $h(\zeta)=\zeta^{-1}v$、$v$ 是 $\|G^{-1}\|$ 的极值单位向量，则输出范数等于 $\|G^{-1}\|$。因此至少在这片数据子空间，不可能用更小的统一常数代替它。

</div>

## 第二十二章　Landweber 滤波与早停

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1** $Bv=\sigma^2v$，且 $A^*y^\delta=\sigma(\sigma c+\eta)v$。式 (22.2) 给出输出系数
$$
 [1-(1-\omega\sigma^2)^k]\,c
   +[1-(1-\omega\sigma^2)^k]\frac{\eta}{\sigma}.
$$
对真实系数的倍率从零趋一；对数据误差的倍率则趋 $1/\sigma$。当 $\omega k\sigma^2$ 小时，分子至多 $\omega k\sigma^2$，误差倍率至多 $\omega k\sigma$，因此在早期很小的奇异值方向还没有被过度放大。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2** 将误差拆成 $\|x_k^\delta-x_k\|+\|x_k-x^\dagger\|$。第一项至多 $\delta\sqrt{\omega k}$，这条证明不依赖源条件；第二项等于 $\|Q^k x^\dagger\|$，命题 22.1 的谱极限使其在 $k\to\infty$ 时趋零。两条条件各控制一项，故收敛成立；没有源条件时不从这里读出一个统一的幂次速率。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3** 若 $h\in\ker A^*$，更新项增加的是 $\omega A^*h=0$，故每一步点相同，尽管数据残差会保留 $h$。进而 $\mathrm{ran}\,A^*$ 始终与 $\ker A$ 正交，所以每次增量的 $\ker A$ 分量为零。从非零初值出发，最终每一步的 $\ker A$ 分量都仍是初值上的那一份；令初值为零才自动选定最小范数分支。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4** 数值上只激发了 $j=k$ 的方向，奇异值是 $1/\sqrt{k}$。用习题 22.1 的公式，输出范数恰等于 $\delta\sqrt k\,[1-(1-1/k)^k]$。由于 $(1-1/k)^k\le e^{-1}$（$k=1$ 时左边是零），即得到所述下界。这是一个固定的紧算子，只是每次选最不利的噪声方向，所以不能在整个噪声类上改进 $\sqrt k$ 的阶数。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5** 令 $t_j=\omega\sigma_j^2$。因为 $(1-t_j)^k\le e^{-kt_j}$，$kt_j\ge\log 2$ 就能保证恢复倍率至少一半；另一方面 $1-(1-t_j)^k\le kt_j$，所以达到一半须有 $kt_j\ge1/2$。代入奇异值，得到充分条件 $j-\tfrac12\le\sqrt{\omega k/\log 2}/\pi$，必要条件 $j-\tfrac12\le\sqrt{2\omega k}/\pi$。两者量阶一致，因此随 $\omega k$ 增大，有常数倍 $\sqrt{\omega k}$ 个方向达到所要求的程度。

</div>

## 第二十三章　差距停步与噪声水平

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1** 零步通过意味着 $\|y^\delta\|\le\tau\delta$，由噪声界得 $\|Ax^\dagger\|=\|y\|\le(\tau+1)\delta$。对 $w$ 使用 (23.4) 以及 $\|B^{\nu+1/2}w\|=\|Ax^\dagger\|$，得
$$
 \|x^\dagger\|\le M^{1/(2\nu+1)}((\tau+1)\delta)^{2\nu/(2\nu+1)}.
$$
所以在这组源条件下，即使一行迭代也不做，零近似的误差仍有对应的噪声幂次上界。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2** $C$ 的两个特征值为 $1/4,0$，故 $r_k^\delta=((3/4)^k,1/4)$。停步要求平方范数至多 $(1/2)^2$，即 $(3/4)^{2k}\le3/16$。$k=2$ 给 $81/256>3/16$，$k=3$ 给 $729/4096<3/16$，因单调性较早的步都不通过。因此 $k_\delta=3$。由 $(x_k^\delta/2)=(1-(3/4)^k)$，得 $x_3^\delta=2(1-27/64)=37/32$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3** 残差为 $((3/4)^k,\delta)$，其范数 $\sqrt{(3/4)^{2k}+\delta^2}$ 对每个有限 $k$ 都严格大于 $\delta$，虽然极限精确等于 $\delta$。第二坐标属于 $\ker A^*$，算法无法调整；它正好用完全部阈值预算，于是还要求第一坐标残差恰好为零。这个算法的有限步并不能做到这一点。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4** 左边是 $t^\nu\|v\|$；右边是
$$
 \|v\|^{1/(2\nu+1)}(t^{\nu+1/2}\|v\|)^{2\nu/(2\nu+1)}
 =t^\nu\|v\|.
$$
故单一谱点取得等号。单看数据空间范数 $t^{\nu+1/2}\|v\|$，要恢复解空间范数仍需乘 $t^{-1/2}$；若 $t$ 可以很小，没有一个统一放大倍数。插值式的另一项 $\|v\|$，也就是源条件中允许的大小，才补上了这个缺口。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5** 阈值由 $\tau\delta$ 提高到 $\tau\eta$，同一序列在较高阈值下达到要求不会更晚。由于 $\eta$ 仍是有效的噪声上界，并且若满足定理的小噪声范围，(23.6) 可用 $\eta$ 重写，但这只给更保守的保证。较早停步使估计出的噪声放大上界变小，同时还可能留有较大偏差。真实误差由两者的大小和方向共同决定，仅由停止步排序不能推出真实误差必然变大或变小。

</div>

## 第二十四章

[返回本章](24_mercer_positive_kernels_and_fredholm_series.md)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 样点矩阵的二次型等于 $|\sum_j a_j x_j|^2$，所以核为正。算子为 $Tf(x)=x\int_0^1 y f(y)\,dy$。其像由函数 $x$ 张成，取 $\phi(x)=\sqrt3 x$ 则 $\|\phi\|_2=1$、$T\phi=\phi/3$，故唯一正本征值为 $1/3$，其余方向为核。于是 $\operatorname{Tr}T=1/3$，和 $\int_0^1 x^2 dx$ 相合。行列式为 $D(z)=1+z/3$，而从核级数看，所有二阶及以上采样行列式因秩至多一而为零。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 算子 $T=a_1\otimes a_1^*+a_2\otimes a_2^*$，因此为正。其像在 $a_1,a_2$ 的张成空间内，在该空间以这两个线性独立向量为基，作用矩阵就是 Gram 矩阵
$$
 G=\begin{pmatrix}
 \langle a_1,a_1\rangle&\langle a_2,a_1\rangle\\
 \langle a_1,a_2\rangle&\langle a_2,a_2\rangle
 \end{pmatrix}
 =\begin{pmatrix}1&1/2\\1/2&1/3\end{pmatrix}.
$$
其正交补上算子为零。迹和行列式与有限维中选择非正交基无关，故
$$
 D(z)=\det(I_2+zG)=1+\tfrac43 z+\tfrac1{12}z^2 .
$$
对角迹积分 $\int_0^1(1+x^2)dx=4/3$，恰给一次项系数。二次项等于 Gram 矩阵的行列式，而不是两个平方范数的简单乘积；其差反映方向并未正交。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 对任意 $f$，算子为 $\sum_{j=1}^m\langle f,\phi_j\rangle\phi_j$，即到这 $m$ 个正交方向张成空间的正交投影。其全部正本征值都为一，个数 $m$，故 $D(z)=(1+z)^m=\sum_{n=0}^m \binom mn z^n$。与定理 24.3 的幂级数系数逐项对照，
$$
 \frac1{n!}\int_{[0,1]^n}\det[K(x_i,x_j)]\,dx_1\cdots dx_n
 =\begin{cases}\binom mn,&0\le n\le m,\\0,&n>m.\end{cases}
$$
高阶为零也可直接从采样矩阵秩至多 $m$ 看出。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 利用 $\min(x,y)=\int_0^1 1_{\{t\le x\}}1_{\{t\le y\}}dt$，任一采样二次型为 $\int_0^1|\sum_j a_j 1_{\{t\le x_j\}}|^2dt\ge0$，故为正核。记 $u=Tf$，直接拆积分求导可得 $u(0)=0$、$u'(1)=0$、$u''=-f$（一般 $L^2$ 输入先在弱意义下成立）。若 $Tf=\lambda f$、$\lambda>0$，可选连续本征函数代表，方程化成
$$
 -u''=\lambda^{-1}u,\qquad u(0)=0,\quad u'(1)=0.
$$
非零解为正弦函数，其角频率 $k=\lambda^{-1/2}$ 必须满足 $\cos k=0$，所以 $k=(j-\tfrac12)\pi$、$j=1,2,\ldots$。反过来 $f(x)=\sin(kx)$ 代入时，$Tf$ 和 $\lambda f$ 具有相同二阶导数与这两个边界条件，二者之差为满足齐次条件的一次函数，只能为零。因此全部正本征值恰为
$$
 \lambda_j=\frac{1}{(j-\tfrac12)^2\pi^2},\qquad j\ge1 .
$$
最后 Mercer 迹公式给 $\sum_j\lambda_j=\int_0^1 K(x,x)dx=\int_0^1 x\,dx=1/2$，无需另外求无穷平方倒数和。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 证明中 $K-K_N$ 为正核，故其任意两点的采样矩阵半正定。两个对角元非负且二阶行列式非负，遂有
$$
 |K(x,y)-K_N(x,y)|^2
 \le (K(x,x)-K_N(x,x))(K(y,y)-K_N(y,y)).
$$
若对角尾误差 $K(x,x)-K_N(x,x)$ 在所有 $x$ 上不超过 $\varepsilon$，则整个正方形上的核误差模不超过 $\varepsilon$。对相应算子差在任意单位 $L^2$ 输入上用 Cauchy–Schwarz，算子范数误差至多其平方可积核范数；因正方形面积为一，该范数不超过 $\varepsilon$。这是真正由核的正性给出的全域误差控制，而不适用于任意非正核的对角误差。

</div>

## 第二十五章

[返回本章](25_fredholm_first_minor_and_resolvent_kernel.md)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** 积分算子为 $Tf=\langle f,b\rangle a$，所以秩至多一。记 $\mu=\langle a,b\rangle=\int_0^1a(t)\overline{b(t)}dt$。普通主子式级数除常数和一次项外全为零，故 $D(z)=1+z\mu$。首余子式的采样矩阵也可分解为一列 $a$ 取样乘一行 $\overline b$ 取样，秩至多一，因此 $n\ge1$ 时的 $(n+1)$ 阶行列式为零，$\Delta(z;x,y)=a(x)\overline{b(y)}$。若 $1+z\mu\ne0$，
$$
 Q_z(x,y)=\frac{a(x)\overline{b(y)}}{1+z\mu},\qquad
 u=f-\frac{z\,\langle f,b\rangle}{1+z\mu}\,a.
$$
若 $1+z\mu=0$ 则 $I+zT$ 不可逆。若 $\mu=0$，这一条件对任何 $z$ 都不会发生，此时 $T^2=0$ 且逆为 $I-zT$，与上述解式相同。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 记 $P_i f=\langle f,\phi_i\rangle\phi_i$，$T=\lambda_1P_1+\lambda_2P_2$。因此 $D(z)=(1+z\lambda_1)(1+z\lambda_2)$。在任一非零处，$T(I+zT)^{-1}=\sum_{i=1}^2 \lambda_i(1+z\lambda_i)^{-1}P_i$，故
$$
 Q_z(x,y)=\frac{\lambda_1}{1+z\lambda_1}\phi_1(x)\overline{\phi_1(y)}
          +\frac{\lambda_2}{1+z\lambda_2}\phi_2(x)\overline{\phi_2(y)}.
$$
乘上 $D(z)$，得到
$$
 \Delta(z;x,y)=\lambda_1(1+z\lambda_2)\phi_1(x)\overline{\phi_1(y)}
              +\lambda_2(1+z\lambda_1)\phi_2(x)\overline{\phi_2(y)}.
$$
这两个式子由连续核对应算子相同的一致性成立；后一个等式最初在 $D(z)\ne0$ 处成立，但两边对每个固定 $x,y$ 都是整函数，故推广到所有 $z$。如果两个本征值相等，在对应的谱极点处首余子式还可能同时为零，不能只用分子的值判断可逆性。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** 二阶主子式逐项展开；由于级数第 $n=2$ 项系数有 $2!$，求二阶导后恰好抵消，故
$$
 D''(0)=\int_0^1\int_0^1
       \bigl(K(x,x)K(y,y)-K(x,y)K(y,x)\bigr)\,dx\,dy .
$$
第一项积分是 $(\int K(x,x)dx)^2=(\operatorname{Tr}T_K)^2$。第二项中，$T_K^2$ 的核为 $L(x,y)=\int K(x,t)K(t,y)dt$，它连续，而且乘积算子为迹类（迹类与有界算子的积仍为迹类）。由定理 25.1 对 $L$ 的对角迹公式得第二项积分等于 $\operatorname{Tr}(T_K^2)$。于是
$$
 D''(0)=(\operatorname{Tr}T_K)^2-\operatorname{Tr}(T_K^2).
$$
第二项一般会使用 $x\ne y$ 处的核值，这正是不同坐标之间相互作用的修正，不能由核对角值平方的积分代替。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 由 Neumann 级数，
$$
 T_K(I+zT_K)^{-1}=T_K-zT_K^2+z^2T_K^3-\cdots .
$$
若记 $K^{(2)}(x,y)=\int_0^1K(x,t)K(t,y)dt$，则对应的核为 $K-zK^{(2)}+O(z^2)$，这里的余项可在 $x,y$ 的一致范数下控制。事实上对 $n\ge1$，算子 $T_K^{n+1}$ 的核可以写为把函数 $K(\cdot,y)$ 送入 $T_K^{n-1}$ 后，再在左侧用 $K(x,\cdot)$ 积分；据 Cauchy–Schwarz，其一致模界为 $\|K\|_\infty^2\|T_K\|^{n-1}$，所以适用的 Neumann 级数还在核的一致范数下收敛。独立地，首余子式恒等式给
$$
 \Delta(z;x,y)=K(x,y)
       +z\left(D'(0)K(x,y)-K^{(2)}(x,y)\right)+O(z^2).
$$
因为 $D(z)=1+zD'(0)+O(z^2)$，两式相除得到 $Q_z=K-zK^{(2)}+O(z^2)$。一次项正是两次核作用的负值。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 令 $Vf(x)=\int_0^x f(y)dy$，其核为 $1_{\{y<x\}}$，在平方上积分为 $1/2$，故 $V$ 为 Hilbert–Schmidt 算子。Fubini 定理给 $V^2f(x)=\int_0^x (x-y) f(y)dy$，即 $T_K=V^2$，所以为迹类。对任意采样组，将 $x_i$ 从小到大同时排列行列，得到严格下三角矩阵（重复值处也为零）；每个正阶普通主子式均为零。因此 $D(z)=1$，且 $I+zT_K$ 对所有复数 $z$ 都可逆。

归纳计算 Volterra 幂：$V^m$（$m\ge2$）的核是 $(x-y)_+^{m-1}/(m-1)!$。从 $m$ 到 $m+1$ 时，只需在 $y<t<x$ 上积分 $(t-y)^{m-1}/(m-1)!$，就得到所称下一项。于是 $T_K^{n+1}=V^{2n+2}$，所以
$$
 Q_z(x,y)=\sum_{n=0}^\infty
      \frac{(-z)^n(x-y)_+^{2n+1}}{(2n+1)!}.
$$
对靠近零的参数，这由 Neumann 级数给出；对其余参数，右侧在全复平面按阶乘一致收敛，而 $Q_z=\Delta(z;\cdot,\cdot)$ 因 $D=1$ 也为整函数，由恒等定理可延拓同一表达。也可直接将此级数代入 $S_z+zT_KS_z=T_K$，按幂次消去每对相邻项。若形式上写成 $x>y$ 时的 $\sin(\sqrt z(x-y))/\sqrt z$，其幂级数正是所列表达，故没有复平方根分支选择问题。

</div>

## 第二十六章

[返回本章](26_carleman_integral_operator_and_mellin_diagonalization.md)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** 核由
$$
 \frac{e^{(t+s)/2}}{e^t+e^s}
 =\frac1{e^{(t-s)/2}+e^{-(t-s)/2}}
 =k(t-s)
$$
得到，所以同时平移两个变量保持差值不变；交换两变量使差值变号，但 $k(-u)=k(u)$。这也说明卷积算子与实轴平移、反射相交换。由乘子公式，
$$
 m(0)=\pi,\qquad
 m((\log2)/\pi)
   =\frac{\pi}{\cosh(\log2)}
   =\frac{4\pi}{5}.
$$
其中 $\cosh(\log2)=(2+1/2)/2=5/4$。乘子是未归一化的核 Fourier 积分；若求酉 Fourier 变换 $\mathcal Fk$ 本身，应再除以 $\sqrt{2\pi}$。在卷积后的算子表示中则恰为 $m$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** 由 $m(\xi)>\lambda_0$ 得 $\cosh(\pi\xi)<\pi/\lambda_0$。$\cosh$ 为偶函数且在非负半轴严格增加，所以频率恰位于
$$
 \left(-\frac{\operatorname{arcosh}(\pi/\lambda_0)}{\pi},
        \frac{\operatorname{arcosh}(\pi/\lambda_0)}{\pi}\right).
$$
其长度是 $2\operatorname{arcosh}(\pi/\lambda_0)/\pi$。当 $\lambda_0=\pi/2$ 时，区间半径为 $\operatorname{arcosh}(2)/\pi=\log(2+\sqrt3)/\pi$，总长度是 $2\log(2+\sqrt3)/\pi$。严格或非严格不等式的端点都是零测集，不影响频率区间的 Lebesgue 测度。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** 由 Mellin 变换的酉性，$\|f\|_2^2=\int_R^{R+1}1\,d\xi=1$。在频率表示中，
$$
 \begin{aligned}
 \|Cf\|_2^2
 &=\int_R^{R+1}\frac{\pi^2}{\cosh^2(\pi\xi)}\,d\xi\\
 &=\pi\bigl(\tanh(\pi(R+1))-\tanh(\pi R)\bigr).
 \end{aligned}
$$
因为 $\cosh(\pi\xi)\ge e^{\pi\xi}/2$（$\xi>0$），积分不超过
$$
 \int_R^{R+1}4\pi^2 e^{-2\pi\xi}d\xi
 =2\pi(1-e^{-2\pi})e^{-2\pi R}.
$$
故 $Cf$ 的平方范数按指数趋零，而输入范数始终为一。这是逆问题不稳定的直接单位向量列，不需要任何本征向量恰好对应零特征值。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** 由值域判据，若有平方可积解，则必要且唯一的变换为
$$
 (\mathcal Mf)(\xi)=\frac{e^{-a|\xi|}\cosh(\pi\xi)}{\pi}.
$$
对 $r=|\xi|\ge0$，有
$$
 \frac{1}{2\pi}e^{-(a-\pi)r}
 \le|(\mathcal Mf)(\xi)|
 \le\frac1\pi e^{-(a-\pi)r}.
$$
因此当 $a>\pi$ 时它平方可积，取酉逆变换就得到唯一解；当 $a=\pi$ 时，它的绝对值在远处仍至少为 $1/(2\pi)$，不平方可积；$a<\pi$ 时它甚至指数增长，同样不平方可积。故所需严格阈值为 $a>\pi$。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** 直接换元求范数，
$$
 \|f_L\|_2^2=\frac1L\int_{e^{-L/2}}^{e^{L/2}}\frac{dx}{x}
 =\frac LL=1 .
$$
上一章计算的配对为
$$
 \langle Cf_L,f_L\rangle=\int_{\mathbb R}(1-|u|/L)_+ k(u)\,du.
$$
对于 $L_2>L_1>0$，括号内因子点态非减，且在 $0<|u|<L_1$ 上严格增加，而 $k(u)>0$，所以整个积分严格增加。每个有限 $L$ 中，括号内因子处处不超过一，且在正测度集合上严格小于一；因此积分严格小于 $\int k=\pi$。最后由主导收敛，$L\to\infty$ 时该积分趋于 $\pi$。所以 $\pi$ 是普适不等式的锐常数，但这些逼近单位向量没有一个达到等号；推论 26.4 进一步说明任何非零平方可积函数都不能取到等号。

</div>

## 第二十七章

[返回本章](27_truncated_carleman_trace_moments_and_eigenvalue_counts.md)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1** 令 $y=\pi\xi$，有
$$
 \int_\mathbb R m(\xi)\,d\xi
 =\int_\mathbb R\operatorname{sech}y\,dy.
$$
再作 $t=e^y$ 的换元，积分变成
$$
 2\int_0^\infty\frac{dt}{1+t^2}=\pi.
$$
类似地，
$$
 \int_\mathbb R m(\xi)^2\,d\xi
 =\pi\int_\mathbb R\operatorname{sech}^2 y\,dy
 =\pi[\tanh y]_{-\infty}^{\infty}=2\pi .
$$
两种矩除以 $2\pi$，得到单位长度的一次迹极限 $1/2$ 和平方迹极限一。一次迹实际对全部 $L$ 都等于 $L/2$；平方迹则只在除以 $L$ 后趋于一。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2** 对积分表达式先关于 $L$ 求导，因端点 $u=\pm L$ 处 $L-|u|=0$，有
$$
 \frac d{dL}\operatorname{tr}K_L^2
 =\int_{-L}^L\frac{du}{4\cosh^2(u/2)}
 =\tanh(L/2).
$$
再从零积分得到 $\operatorname{tr}K_L^2=2\log\cosh(L/2)$。对 $L=\log4$，$L/2=\log2$，所以
$$
 \operatorname{tr}K_{\log4}^2=2\log(5/4),\qquad
 \operatorname{tr}K_{\log4}=\log2.
$$
此特定窗中平方迹小于一次迹，因为 $2\log(5/4)=\log(25/16)<\log2$。这不意味着所有窗都具有同样大小关系：长窗的单位长度极限分别是一与 $1/2$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3** 由迹矩定理并作 $y=\pi\xi$ 换元，
$$
 \frac1{2\pi}\int_\mathbb R m(\xi)^3\,d\xi
 =\frac\pi2\int_{-\infty}^\infty \operatorname{sech}^3 y\,dy .
$$
以 $t=\tanh y$ 换元，$dt=\operatorname{sech}^2 y\,dy$ 且 $\operatorname{sech}y=\sqrt{1-t^2}$，所以
$$
 \int_{-\infty}^\infty \operatorname{sech}^3y\,dy
 =\int_{-1}^1\sqrt{1-t^2}\,dt=\frac\pi2 .
$$
后一个积分是单位半圆的面积。因此第三幂的单位长度极限为 $\pi^2/4$。这里的指数三作用在本征值上，极限相应地作用在乘子三次方上，而不是将一次迹的极限简单立方。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4** 定理 27.5 给
$$
 \lim_{L\to\infty}N_L(\pi/2)/L
 =\frac{\operatorname{arcosh}2}{\pi^2}
 =\frac{\log(2+\sqrt3)}{\pi^2}.
$$
粗上界来自每个被计入的本征值都严格大于 $\pi/2$，故
$$
 (\pi/2)N_L(\pi/2)\le\sum_j\lambda_j(L)=L/2,
 \qquad N_L(\pi/2)/L\le 1/\pi .
$$
极限严格为正，所以当 $L$ 足够大时计数至少为一，从而最大本征值 $\lambda_1(L)>\pi/2$。也可直接从命题 27.1 的最大本征值趋于 $\pi$ 推出同一结论。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5** 测试函数满足 $\varphi(\lambda)=\lambda h(\lambda)$，其中 $h(\lambda)=\pi-\lambda$ 连续。因此定理 27.4 或前两个迹矩直接给
$$
 \begin{aligned}
 \lim_{L\to\infty}\frac1L\sum_j\lambda_j(L)(\pi-\lambda_j(L))
 &=\pi\cdot\frac12-1\\
 &=\frac{\pi}{2}-1>0.
 \end{aligned}
$$
最大本征值趋于 $\pi$ 只意味着它自己的这一测试值趋于零；整个谱和包含随窗长度增加的一族其余本征值，不能用最大值替代全部分布。事实上测试值在 $0<\lambda<\pi$ 内严格正，谱计数极限表明存在按窗长度增长的大量本征值处在内部阈值范围内，因而得到正的单位长度极限并不矛盾。

</div>

## 第二十八章

[返回本章](28_stieltjes_transform_poisson_inversion_and_atoms.md)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1** 变换为
$$
 S_\mu(z)=\frac2{-1-z}+\frac3{2-z}.
$$
区间 $[-1,2]$ 内部没有质量，两个端点分别有二和三的原子，因此反演极限为 $(2+3)/2=5/2$。在 $a=-1$ 处，
$$
 \eta\operatorname{Im}S_\mu(-1+i\eta)
 =2+\frac{3\eta^2}{9+\eta^2}\longrightarrow2.
$$
这直接分辨出端点只获得一半的区间反演贡献和单点反演的完整原子质量。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2** 直接对原变量 $s$ 积分得到
$$
 u_\eta(x)=\frac1\pi\left[\arctan\frac{1-x}{\eta}
 +\arctan\frac{x}{\eta}\right].
$$
当 $x=0$ 时两项分别趋于 $\pi/2$ 和零，故极限为 $1/2$；当 $x=1/2$ 时两项都趋于 $\pi/2$，故极限为一；当 $x=1$ 时又得到 $1/2$。端点的半值来自对称 Poisson 核跨越密度跳跃，并不意味着均匀测度在两端具有原子：它在每个单点的质量均为零。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3** 代入 (28.5) 得
$$
 \left|\int\varphi u_\eta-\int\varphi\,d\mu\right|
 \le\frac{2}{100\pi}(3\log(10001)+4)<0.202.
$$
这是一条由总质量及测试函数的有界性、Lipschitz 常数产生的保证，不要求测度具有密度或有限的二阶矩。实际误差可以更小。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4** 根据虚部的公式，
$$
 y\operatorname{Im}S_\mu(iy)
 =\int_\mathbb R\frac{y^2}{s^2+y^2}\,d\mu(s).
$$
对每个固定 $s$，分数随 $y\to\infty$ 趋于一且始终不超过一。由于测度有限，支配收敛给极限 $\mu(\mathbb R)$。证明未要求 $\int s^2\,d\mu$ 有限；若想进一步获得具体的误差衰减速率，矩信息才可能有用。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5** 由紧支撑展开，
$$
 S_\mu(z)=-\frac1z-\frac{2}{3z^2}-\frac1{2z^3}+R(z).
$$
支撑在单位区间且总质量为一，所以每个高阶矩都满足 $0\le m_k\le1$。因此 $|z|>1$ 时余项有界于几何级数
$$
 |R(z)|\le\sum_{k=3}^\infty |z|^{-k-1}
 =\frac1{|z|^3(|z|-1)}.
$$
这个误差界仅依赖紧支撑和总质量；它不需要知道更高阶的实际矩值。

</div>

## 第二十九章

[返回本章](29_hausdorff_moments_and_binomial_measure_reconstruction.md)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1** $\Delta m_k=(a-1)a^k$，故反复差分得
$$
 (-1)^j\Delta^jm_k=a^k(1-a)^j\ge0.
$$
于是 $w_{N,j}=\binom Nj a^j(1-a)^{N-j}$，恰为参数 $a$ 的二项分布相应概率。原矩由单点概率测度 $\delta_a$ 明显产生；由 Hausdorff 定理唯一性，这就是唯一原测度。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2** 权重是 Bernstein 基对均匀测度的积分，
$$
 w_{N,j}=\binom Nj\int_0^1 x^j(1-x)^{N-j}\,dx.
$$
对积分逐次分部（或由二项 Beta 积分公式）得 $\int_0^1 x^j(1-x)^{N-j}dx=j!(N-j)!/(N+1)!$。与二项系数相乘即得 $w_{N,j}=1/(N+1)$，与 $j$ 无关。因此该测度的离散恢复恰为 $N+1$ 个等距网格点上的均匀概率测度。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3** 首先二阶有限差分给
$$
 m_0-2m_1+m_2=1-\frac32+\frac13=-\frac16<0,
$$
但它应当等于 $\int(1-x)^2\,d\mu\ge0$。其次由概率测度下的 Cauchy–Schwarz（总质量为一），应有 $m_1^2\le m_2$，而 $9/16>1/3$。两个必要条件均被违反，所以任何后续矩取值都不能令此前三项成为单位区间上非负概率测度的矩。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4** 代入 (29.5)，$m_0=2,L=3,N=100$，得误差不超过 $3\cdot2/(2\cdot10)=3/10$。对 $k=0$，权重和恒为 $m_0$；对 $k=1$，因为 $(j)_1/(N)_1=j/N$，(29.3) 恰给 $\int x\,d\mu_N=m_1$。所以总质量和一阶矩精确保持，并不是只有渐近收敛。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5** 零阶至四百阶共 $401$ 项，故取 $N=400$。$z=2+i$ 到区间 $[0,1]$ 的最近点为一，距离 $\delta=\sqrt2$。变换误差界为
$$
 |S_{\mu_N}(2+i)-S_\mu(2+i)|
 \le\frac1{2\delta^2\sqrt N}=\frac1{80}.
$$
这条估计以到支撑集的距离为参数；若观测点更靠近支撑，其核函数随位置变化的 Lipschitz 常数可能按 $\delta^{-2}$ 增大，不能从当前一个远场点的界直接推出轴附近的同一精度。特别是保留有限矩并不意味着能无损还原任意细小的测度特征。

</div>

## 第三十章

[返回本章](30_power_law_laplace_karamata_tauberian_equivalence.md)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1** 直接积分 $U(t)=\int_0^t3x^2dx=t^3$。变换用 $u=sx$ 计算，
$$
 L(s)=3s^{-3}\int_0^\infty e^{-u}u^2du=3\Gamma(3)s^{-3}=6s^{-3}.
$$
所以本章的参数是 $\alpha=3,C=6$；$C/\Gamma(\alpha+1)=6/\Gamma(4)=6/6=1$，恰为累计函数的三次幂前系数。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 定理 30.3 给 $C=12,\alpha=2$，故
$$
 U(t)\sim\frac{12}{\Gamma(3)}t^2=6t^2.
$$
于是 $U(3t)/U(t)\to6(3t)^2/(6t^2)=9$。该结果是对正累计函数的增长比例判断，不要求 $U$ 在每个点可微，也不能未经其他条件直接求其导数渐近。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 定理中的极限 $\nu$ 具有密度 $C y^{\alpha-1}/\Gamma(\alpha)$。在指数坐标 $z=e^{-y}$ 下先赋权 $e^{-y}$，所以
$$
 \int_{[0,1]}1\,d\rho
 =\frac C{\Gamma(\alpha)}\int_0^\infty e^{-y}y^{\alpha-1}dy=C,
$$
而一阶矩再乘一个 $e^{-y}$，变为
$$
 \int_{[0,1]}z\,d\rho
 =\frac C{\Gamma(\alpha)}\int_0^\infty e^{-2y}y^{\alpha-1}dy
 =C2^{-\alpha}.
$$
该两项正对应原缩放变换在倍数一和二的参数下的极限。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 零点原子质量为一，其 Laplace 变换恒为一。密度部分由 Gamma 换元给 $\Gamma(\alpha)s^{-\alpha}$，故
$$
 L(s)=1+\Gamma(\alpha)s^{-\alpha}.
$$
因为 $\alpha>0$，变换主项随 $s\downarrow0$ 发散，原子的有界贡献乘 $s^\alpha$ 后趋零，所以主渐近不变。累计函数为 $U(t)=1+t^\alpha/\alpha$，大 $t$ 时原子的固定贡献同样消失，与 $C/\Gamma(\alpha+1)=1/\alpha$ 一致。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5** 半开区间的测度恰等于累计差：
$$
 \mu((t,2t])=U(2t)-U(t).
$$
由定理 30.3，对两项分别按同一尺度归一化，
$$
 t^{-\alpha}\mu((t,2t])
 \longrightarrow\frac C{\Gamma(\alpha+1)}(2^\alpha-1).
$$
此处仅利用非负测度的累计函数及其渐近，原测度即使存在跳跃或完全不具 Lebesgue 密度也仍成立。区间采用半开形式，端点原子已由累计差准确处理。

</div>

## 第三十一章

[返回本章](31_monotone_density_and_generating_function_tauberian_limits.md)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1** 由单调密度定理 $D=5,\alpha=3$，可得
$$
 f(t)\sim 15t^2.
$$
它趋向无穷。若 $f$ 最终非增，取进入单调阶段的某个有限位置，此后的函数值就不能超过该处有限值，与趋向无穷矛盾。所以这里与结果相容的单调方向是最终非减。定理本身同时允许两个方向，但输入渐近的次数会排除不相容者。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2** $C=2,\alpha=1/2$。累计 Tauber 极限给
$$
 U(t)\sim\frac{2}{\Gamma(3/2)}t^{1/2}
 =\frac4{\sqrt\pi}t^{1/2}.
$$
由于密度最终单调，进一步得 $f(x)\sim (2/\sqrt\pi)x^{-1/2}$，正好也可从推论 31.2 直接读取。此结果趋向零且最终为正，通常与最终非增的方向相容，而非一个正的最终非减函数。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3** 累计积分为 $U(t)=t+\frac12\sin t$，所以 $U(t)\sim t$。Laplace 变换为
$$
 L(s)=\frac1s+\frac12\frac{s}{s^2+1}.
$$
后项是利用 $\int_0^\infty e^{-sx}\cos x\,dx=\operatorname{Re}(1/(s-i))=s/(s^2+1)$ 得到。故 $sL(s)=1+s^2/[2(s^2+1)]\to1$。但 $f(x)$ 在 $1/2$ 和 $3/2$ 之间持续振荡，没有极限。累计渐近成立，密度不收敛，正好说明最终单调性不能随意删除。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** 用生成函数部分和定理，$C=6,\alpha=3$，故
$$
 \sum_{k=0}^n a_k\sim\frac6{\Gamma(4)}n^3=n^3.
$$
若数列最终单调，再由离散单调密度结论给
$$
 a_n\sim\frac6{\Gamma(3)}n^2=3n^2.
$$
这是在原部分和渐近之外额外利用单调性新取得的信息。没有单调条件，不能将三次部分和直接作形式上的逐项差分并把主项宣称为单项渐近。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 几何级数求导给 $\sum_{n\ge0}(n+1)r^n=(1-r)^{-2}$，故
$$
 A(r)=\frac1{(1-r)^2}+\frac1{(1+r)^2}
 \sim(1-r)^{-2}.
$$
定理 31.4 取 $C=1,\alpha=2$，得 $\sum_{k=0}^n a_k\sim n^2/2$。但偶数项等于 $2(n+1)$、奇数项等于零，所以 $a_n/n$ 沿偶数趋于二、沿奇数恒为零，没有共同极限。此例数列非负，但不最终单调，因而部分和 Tauber 结论成立而单项结论不成立。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1** 取 $r=\lambda^2v^2$，$dr=2\lambda^2v\,dv$。于是
$$
 \int_0^\infty \frac{\lambda}{\pi\sqrt r(r+\lambda^2)}\,dr
 =\frac2\pi\int_0^\infty\frac{dv}{1+v^2}
 =\frac2\pi\cdot\frac\pi2=1 .
$$
这直接验证了半阶情形的密度归一化。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2** 由定理 32.1 后的两个首项，在零点，矩的被积函数与正的常数倍 $r^{p+\alpha-1}$ 渐近等价，积分有限恰要求 $p+\alpha>0$；而在无穷远与 $r^{p-\alpha-1}$ 渐近等价，要求 $p-\alpha<0$。其他紧区间内无奇点，故合并得到充要条件 $-\alpha<p<\alpha$。两个等号对应 $r^{-1}$，均对数发散。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3** 由正混合求导，
$$
 U''(t)=\int_0^\infty r^2e^{-rt}\rho(r)\,dr>0 .
$$
所以 $U$ 在正时间区间严格凸。令 $R,S$ 为在密度 $\rho$ 下相互独立的两个变量。固定时间 $t,v>0$，因函数 $r\mapsto e^{-tr}$ 与 $r\mapsto e^{-vr}$ 都递减，两者在同一对变量间的差的乘积非负。于是
$$
 \begin{aligned}
 &U(t+v)-U(t)U(v)\\
 &\quad=\frac12\mathbb E[(e^{-tR}-e^{-tS})
                         (e^{-vR}-e^{-vS})]\ge0.
 \end{aligned}
$$
展开乘积并利用独立性即可核对恒等式。实际上因密度非原子且两个函数严格递减，右边严格为正。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4** 取 $\alpha=1/2,\lambda=2$，有 $\sin(\pi\alpha)=1$，$\Gamma(1/2)=\sqrt\pi$、$\Gamma(3/2)=\sqrt\pi/2$。在定理 32.3 分别令 $n=0,1$，得到
$$
 U(t)\sim\frac1{2\sqrt\pi}t^{-1/2},\qquad
 -U'(t)\sim\frac1{4\sqrt\pi}t^{-3/2}.
$$
第二个首项依据导数的独立积分表示取得，不是直接对一个未经证明可逐项求导的渐近式求导。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5** 对 $t>0$ 令 $\rho_t(r)=e^{-rt}\rho(r)/U(t)$，这是严格正的概率密度，且所有正整数阶矩均有限。定义 $a(t)=-U'(t)/U(t)$，则 $a(t)=\int r\rho_t(r)\,dr$。直接求导，
$$
 a'(t)=-\frac{U''(t)}{U(t)}+\frac{U'(t)^2}{U(t)^2}
      =-\operatorname{Var}_{\rho_t}(R)<0 .
$$
方差严格正，因为 $\rho_t$ 不是集中在一个点的测度。因此所给函数严格递减。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1** 由 $G=-U'/\lambda$ 或正混合的 Tonelli 换序，
$$
 \int_0^\infty G(t)\,dt=\frac{U(0)-U(\infty)}{\lambda}
 =\frac1\lambda .
$$
Laplace 变换在正实点 $s=\lambda^{1/\alpha}$ 的值为
$$
 \frac1{(\lambda^{1/\alpha})^\alpha+\lambda}=\frac1{2\lambda}.
$$

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2** 由命题 33.1 的累计积分及定理 33.2，
$$
 u(t)=u_0U(t)+\frac{c}{\lambda}(1-U(t))
 =\frac{c}{\lambda}+
   (u_0-c/\lambda)U(t).
$$
若 $u_0=0,c>0$，则 $u(t)=c(1-U(t))/\lambda$。因对 $t>0$ 有 $U'(t)<0$，它严格增加。由 $U(t)\to0$ 得其极限为 $c/\lambda$，其值从零增加到该极限以下。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3** 代入幅度界，
$$
 |u(t)|\le2U(t)+\frac64(1-U(t))
 =\frac32+\frac12U(t)\le2.
$$
因 $U(t)\to0$，此时间依赖上界趋于 $3/2$。注意如果只知道输入的统一上界，而不知道实际输入是否存在极限，不能据此声称 $u(t)$ 本身一定趋于 $3/2$。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4** 此时齐次初值和常值极限都为零，偏离函数就是 $h=f$，且
$$
 \int_0^1(1-s)\,ds=\frac12.
$$
核长时间常数为
$$
 \frac{\sin(\pi/2)\Gamma(3/2)}{\pi}
 =\frac1{2\sqrt\pi}.
$$
由定理 33.4 得 $t^{3/2}u(t)\to1/(4\sqrt\pi)$，因此 $u(t)\sim(4\sqrt\pi)^{-1}t^{-3/2}$。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5** 相同初值使齐次项相消，于是
$$
 |u_1(t)-u_2(t)|\le
 \int_0^tG(t-s)|f_1(s)-f_2(s)|\,ds
 \le\frac{1-U(t)}{\lambda}\|f_1-f_2\|_\infty.
$$
正核保证没有绝对值估计损失的必要性：取 $f_1-f_2\equiv c>0$，两解之差精确等于 $c(1-U(t))/\lambda$，恰达到该界。因而对统一有界输入差类，这个每个时刻的 Lipschitz 常数不能降低。

</div>

## 第三十四章

[回到本章习题](34_inverse_stable_clock_and_laplace_mixture.md#习题)

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1** 大于 $\varepsilon$ 的跳跃率为
$$
 \frac{\alpha}{\Gamma(1-\alpha)}\int_\varepsilon^\infty r^{-1-\alpha}\,dr
 =\frac{\varepsilon^{-\alpha}}{\Gamma(1-\alpha)}.
$$
而小于 $\varepsilon$ 的跳幅和的期望为
$$
 \frac{\alpha}{\Gamma(1-\alpha)}\int_0^\varepsilon r^{-\alpha}\,dr
 =\frac{\alpha\,\varepsilon^{1-\alpha}}{(1-\alpha)\Gamma(1-\alpha)} .
$$
当阈值趋零，第一式的计数率发散，第二式的总幅期望反而趋零。这两件事并不矛盾。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2** 由逆事件关系，任何 $\mu>0$ 都有
$$
 \mathbb P(E_t>s)\le\mathbb P(D_s\le t)
    \le e^{\mu t}\mathbb E e^{-\mu D_s}
    =e^{\mu t-s\mu^\alpha}.
$$
对非负变量，$m$ 阶矩等于 $\int_0^\infty m s^{m-1}\mathbb P(E_t>s)\,ds$；选固定 $\mu>0$，右侧被有限的多项式乘指数衰减的积分所控制。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3** $(34.4)$ 乘 $s$ 后在运行时间上积分，得 $\mu^{\alpha-1}(\mu^\alpha)^{-2}=\mu^{-1-\alpha}$；乘 $s^2$ 则得 $2\mu^{-1-2\alpha}$。用 $\mathcal L_t[t^\beta/\Gamma(1+\beta)]=\mu^{-1-\beta}$，逆回分别为 $t^\alpha/\Gamma(1+\alpha)$ 与 $2t^{2\alpha}/\Gamma(1+2\alpha)$。因此不能用“把物理时间当作运行时间”来代替求平均。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4** $s^{1/\alpha}D_1$ 对参数 $\mu$ 的变换为 $e^{-(\mu s^{1/\alpha})^\alpha}=e^{-s\mu^\alpha}$，与 $D_s$ 一致，故分布相同。取 $s,t>0$，
$$
 \mathbb P(E_t>s)=\mathbb P(s^{1/\alpha}D_1<t)
 =\mathbb P((s/t^\alpha)^{1/\alpha}D_1<1)
 =\mathbb P(E_1>s/t^\alpha).
$$
从而得到目标分布关系；两式对 $t=0$ 也按初值一致。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5** 设 $F(s)=\int_0^\infty t^{-1/2}e^{-t-s^2/(4t)}\,dt$。对 $s>0$ 求导后出现 $-(s/2)\int_0^\infty t^{-3/2}e^{-t-s^2/(4t)}\,dt$。代换 $u=s^2/(4t)$，后积分恰为 $2F(s)/s$，所以 $F'=-F$。由 $F(0)=\sqrt\pi$，得 $F(s)=\sqrt\pi e^{-s}$。再在一般 $\mu$ 下令 $v=\mu t$，有
$$
 \int_0^\infty e^{-\mu t}\frac{e^{-s^2/(4t)}}{\sqrt{\pi t}}\,dt
 =\mu^{-1/2}e^{-s\sqrt\mu},
$$
即 (34.4)。候选密度在 $s>0$ 积分为一；对任意有界连续的 $s$ 测试函数积分，时间变换与 $\nu_t$ 一致，两边在 $t>0$ 都弱连续，因此由变换唯一性，每个正时刻的概率分布都相同。

</div>

## 第三十五章

[回到本章习题](35_fractional_heat_kernel_mass_scaling_and_memory.md#习题)

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** $\Gamma(3/2)=\sqrt\pi/2$，故二阶矩为 $(8/\sqrt\pi)t^{1/2}$。均方根宽度为 $\sqrt{8/\sqrt\pi}\,t^{1/4}$，幂次为 $1/4$，不是普通二维热核的 $1/2$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** 由 Tonelli 和普通高斯质量一，$\|q_t\|_1=1$。卷积的 Young 不等式给 $\|q_t*u_0\|_p\le\|q_t\|_1\|u_0\|_p=\|u_0\|_p$，对两个端点 $p=1,\infty$ 也成立。不必要求核在每个空间点都有有限值，只需它作为 $L^1$ 密度存在。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** 两个独立的中心对称位移相加后，二阶矩正好相加，所以 $q_t*q_t$ 的二阶矩为 $4d\,t^\alpha/\Gamma(1+\alpha)$。$q_{2t}$ 则为 $2d(2t)^\alpha/\Gamma(1+\alpha)$。两值之比为 $2^{1-\alpha}>1$，所以独立拼接两段的分布更宽，不能等同于原时间演化。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** 条件于 $E_t=s$，两个坐标是独立的中心高斯，其方差各为 $2s$。所以 $\mathbb E[X_1^2X_2^2]=4\mathbb E E_t^2$，而 $\mathbb E[X_i^2]=2\mathbb E E_t$，故协方差为
$$
 4\operatorname{Var}(E_t)=4t^{2\alpha}
       \left(\frac{2}{\Gamma(1+2\alpha)}
                    -\frac{1}{\Gamma(1+\alpha)^2}\right).
$$
对固定 $t>0$、足够小的 $s>0$，因 $D_s$ 几乎处处趋向零，$\mathbb P(E_t>s)>0$。同时长度超过 $t$ 的跳跃在任意正运行时间窗有正概率出现，故 $\mathbb P(E_t\le s)>0$。于是 $E_t$ 不恒定，协方差严格正，说明混合后两坐标并不独立。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** 普通周期热算子在该模态的乘子是 $e^{-s\eta}$，故混合后为 $\mathbb E e^{-\eta E_t}$。其 Laplace 变换由 (34.4) 给 $\mu^{\alpha-1}/(\mu^\alpha+\eta)$，也可认作 $E_\alpha(-\eta t^\alpha)$ 的变换。当 $\eta=0$，随机指数恒为一，因此周期常数模态保持不变，变换退化为 $1/\mu$。

</div>


## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

直接积分 $F_t(s)=\int_0^s e^{-v^2/(4t)}dv/\sqrt{\pi t}$，因为密度在零点连续，故平均 $F_t(s)/s\to1/\sqrt{\pi t}$。另一方面 $\alpha=1/2$ 时 $c_t=t^{-1/2}/\Gamma(1/2)=1/\sqrt{\pi t}$，恰相同。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

在一维 $q_t(0)=(4\pi)^{-1/2}\mathbb E E_t^{-1/2}$，命题36.2给 $\mathbb E E_t^{-1/2}=\Gamma(1/2)t^{-1/4}/\Gamma(3/4)$，所以 $q_t(0)=t^{-1/4}/(2\Gamma(3/4))$。时间幂次为 $-1/4$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

三维 $d/2-1=1/2$，所以 $q_t(r)\sim c_t/(4\pi r)$；四维 $d/2-1=1$，有 $q_t(r)\sim c_t/(4\pi^2 r^2)$。两系数分别是 $t^{-\alpha}/(4\pi\Gamma(1-\alpha))$ 与 $t^{-\alpha}/(4\pi^2\Gamma(1-\alpha))$，均按 $t^{-\alpha}$ 变化。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

在零附近 $F_t(s)\ge(c_t/2)s$，故 (36.2) 中 $\beta=1$ 时积分下界含 $(c_t/2)\int_0^\delta ds/s=\infty$。对 $\alpha=1/2,\beta=1/2$，负矩有限，(36.3) 给其值为 $\sqrt\pi t^{-1/4}/\Gamma(3/4)$。不同负阶绝不应混作同一个可积条件。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

三维由习题36.3知 $q_t(s)\sim c_t/(4\pi s)$。对任意充分小正半径 $s$，该渐近式给相对误差趋零的上下夹逼，故在球的极坐标积分中
$$
 \int_{|x|<r}q_t(x)dx =4\pi\int_0^r q_t(s)s^2ds
            \sim c_t\int_0^r s\,ds = c_t r^2/2 .
$$
中心高度发散，却只在越来越小的体积中出现；球内总质量反而趋零。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

由 (37.1)，$1\le v<5/3$ 是全部可积范围，不包括端点。$p=2<5/2$，定理37.3要求 $1/r=1/2-2/5=1/10$，故 $r=10$。时间因子为 $t^{-\alpha}$，即 (37.3) 中 $-\alpha d(1/p-1/r)/2=-\alpha$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

三维 $q_t(r)\sim c_t/(4\pi r)$，故三次方在原点附近积分与 $\int_0^\delta r^{-1}dr$ 同敛散，发散。命题37.2取 $R_d=3$ 得 $\|Q_tf\|_{3,\infty}\le C A_1 t^{-\alpha}\|f\|_1$。弱范数只要求集合 $\{|u|>\lambda\}$ 的测度不超过相应的 $\lambda^{-3}$ 量级；它不要求 $\int |u|^3$ 有限。故与强核范数的发散不矛盾。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

关系 $1+0=1/2+1/v$ 给 $v=2$。二维核有全部有限 $L^v$ 范数，因而 $\|q_t\|_2=t^{-\alpha/2}\|q_1\|_2$。Young 不等式给 $\|Q_tf\|_\infty\le C t^{-\alpha/2}\|f\|_2$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

取 $f_\delta=\delta^{-4}\mathbf1_{B_\delta}$，其 $L^1$ 范数为单位四维球的体积。由 (36.4)，近原点 $q_t(x)\ge c|x|^{-2}$，于是 $Q_tf_\delta(x)\ge c'\delta^{-2}$ 在 $B_\delta$ 成立。对其三次方在球内积分再取三次根，$\|Q_tf_\delta\|_3\ge c''\delta^{-2+4/3}=c''\delta^{-2/3}$，发散。正好 $1-1/3=2/3>2/4$，超过许可光滑增益。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

一维核径向非增，且在零点连续，由 (36.4)，其上确界为 $q_t(0)=t^{-\alpha/2}/(2\Gamma(1-\alpha/2))$。Young 不等式给相应算子范数上界。取 $f_\delta=(2\delta)^{-1}\mathbf1_{[-\delta,\delta]}$，其 $L^1$ 范数为一，$Q_tf_\delta(0)=(2\delta)^{-1}\int_{-\delta}^{\delta}q_t(y)dy\to q_t(0)$。卷积连续，故零点数值不超过本质上确界。由此得到匹配下界，算子范数就等于上述常数。

</div>


## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

反复微分给 $f^{(m)}(x)=(-1)^m(m+1)!\,x^{-m-2}$，所以交替导数均严格正。由 $\Gamma(2)=1$ 及换元 $\int_0^\infty s e^{-xs}ds=x^{-2}$，表示测度为 $\mu(ds)=s\,ds$，局部有限而总质量无穷。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

$\Delta_h e^{-cx}=e^{-cx}(e^{-ch}-1)$。每再施加一次差分就乘同一个常数，故
$$
 (-1)^m\Delta_h^m f(x)=e^{-cx}(1-e^{-ch})^m\ge0.
$$
与完全单调性质的 (38.5) 一致。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

$a_k^{(n)}=e^{-2k/n!}=(e^{-2/n!})^k$，所以 Hausdorff 唯一性给 $\beta_n=\delta_{e^{-2/n!}}$。映射 $u\mapsto u^{n!}$ 把该原子送到 $e^{-2}$，所以所有 $\zeta_n=\delta_{e^{-2}}$。弱极限同一，经过 $s=-\log y$ 把 $e^{-2}$ 送到二，最终 $\mu=\delta_2$。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

$\mu_a(ds)=e^{-as}ds$，其质量为 $1/a$，且
$\int_0^\infty e^{-xs}e^{-as}ds=1/(x+a)=f_a(x)$。
若 $b>a$，乘指数倾斜 $e^{-(b-a)s}$ 后得到 $e^{-bs}ds=\mu_b(ds)$，吻合 (38.7)。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

$f(x)=e^{-x}+e^{-3x}$，故 $\mu=\delta_1+\delta_3$。由对数凸性证明中的 Cauchy–Schwarz，等号要求 $s$ 在倾斜测度 $e^{-xs}\mu(ds)$ 下几乎处处为常数。两个原子的质量始终严格正、位置不同，故等号不可能，$(\log f)''>0$，所以严格凸。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

常数 $b=2$、线性系数 $a=3$，正跳跃测度 $\nu=\delta_4$。导数 $f'(x)=3+4e^{-4x}$，在 $x\to\infty$ 时趋三，与漂移系数一致。导数的表示测度为 $3\delta_0+4\delta_4$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

零端 $\int_0^1s(e^{-s}/s)ds=\int_0^1e^{-s}ds<\infty$；无穷远 $\int_1^\infty e^{-s}/s\,ds\le\int_1^\infty e^{-s}ds<\infty$。令 $F(x)=\int_0^\infty(1-e^{-xs})e^{-s}ds/s$，依定理39.1的合法微分得 $F'(x)=\int e^{-(x+1)s}ds=1/(x+1)$，且 $F(0+)=0$。两者唯一确定 $F(x)=\log(1+x)$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

$\Gamma(1/2)=\sqrt\pi$，故 $\nu(ds)=s^{-3/2}ds/(2\sqrt\pi)$，$a=b=0$。零端以 $s$ 加权后 $\int_0^1 s^{-1/2}ds=2$，无穷端 $\int_1^\infty s^{-3/2}ds=2$，两块均有限，满足 (39.2)。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

此处 $b=a=0,\nu=\delta_2,m=1$。故
$$
 \rho_t=e^{-t}\sum_{k=0}^\infty\frac{t^k}{k!}\delta_{2k}.
$$
质量 $e^{-t}e^t=1$，Laplace 变换为 $e^{-t}\sum_k(t e^{-2x})^k/k!=e^{-t+t e^{-2x}}=e^{-t(1-e^{-2x})}$。这验证每个系数都为正且表示显式可核对。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

表示中 $\nu=0$，故 $\rho_t=e^{-tb}\delta_{ta}$。其 Laplace 变换为 $e^{-tb}e^{-tax}$。卷积 $\rho_t*\rho_s=e^{-(t+s)b}\delta_{(t+s)a}=\rho_{t+s}$。对 $t>0$，总质量等于一当且仅当 $b=0$；$t=0$ 时无论 $b$ 为何均为 $\delta_0$。

</div>


## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

(40.5) 的常数和线性系数分别为 $a=2,b=3$，测度 $\mu=5\delta_4$。由 $m(r)=\int s e^{-sr}\mu(ds)$，密度为 $20e^{-4r}$，且 $\int_0^\infty(1-e^{-xr})20e^{-4r}dr=5x/(x+4)$。除以 $x$ 后为 $F(x)/x=2/x+3+5/(x+4)$，正是 Stieltjes 表示。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

$g'=-x^{-2}-3(x+4)^{-2}$，$g''=2x^{-3}+6(x+4)^{-3}$。对任意 $k\ge1$，
$$
 (-1)^k g^{(k)}(x)=k!\left(x^{-k-1}+3(x+4)^{-k-1}\right)>0.
$$
又 $g(x)>0$，所以包括零阶在内完全单调。常数项二对所有正阶导数无贡献。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

用 (40.6) 对 $\mu(ds)=\mathbf1_{\{s\ge1\}}ds/s$ 交换积分，得到
$$
 \log(1+x)=\int_0^\infty(1-e^{-xr})
                  \left(\int_1^\infty e^{-sr}ds\right)dr
           =\int_0^\infty(1-e^{-xr})e^{-r}\frac{dr}{r}.
$$
密度 $e^{-r}/r$ 本身正是非负测度 $\mathbf1_{\{s\ge1\}}ds$ 的 Laplace 变换，所以完全单调。其零端按 $r$ 加权为 $e^{-r}$ 可积，无穷端指数衰减，满足 Bernstein 表示条件。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

普通 Bernstein 表示为 $a=b=0,\nu=\delta_1+2\delta_3$。由定理39.1的唯一性，其他 Bernstein 表示的测度必须相同。该测度在两个单点各有正质量，而所有对 Lebesgue 测度绝对连续的测度对任一单点质量为零，因此不可能改为具有完全单调密度的表示。故它是普通 Bernstein 函数，但不是完全 Bernstein。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

两端原子质量是 $2,3$，中间 $\mu=4\delta_1$ 加权后质量为 $4/(1+1)=2$，对应 $t=1/2$。故 $\rho=2\delta_0+2\delta_{1/2}+3\delta_1$。其总质量为七，和 $g(1)=2+3+2=7$ 相同。由 (40.8)，$g'(1)=-[2+2(1/2)]=-3$，直接微分也为 $-2-4/4=-3$。$x\to\infty$ 时 $g\to3$，$x\downarrow0$ 时 $xg\to2$，分别为一端和零端的原子质量。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

$1/g=(x+3)/2=3/2+x/2$，所以 $A=3/2,B=1/2$，原子测度为空，函数是一次多项式，无有限极点。原 $g$ 只有 $-3$ 一个极点，没有有限零点；这也与 $b=0,n=1$ 的引理41.1一致。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

$g(x)=2(x+1)/[x(x+2)]$，故极点为 $0,-2$，零点为 $-1$，正好夹在极点之间。倒数
$$
 \frac{x(x+2)}{2(x+1)}
       =\frac x2+\frac{x}{2(x+1)}
$$
具有零常数、线性系数 $1/2$、一个 $s=1$ 的权重 $1/2$，全为非负。极点 $-1$ 的留数为 $-1/2$，符合定理41.2的符号要求。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

$F(x)=(2x+2)/(x+2)$，极点 $-2$、零点 $-1$，后者位于最右极点与零之间。倒数
$$
 \frac{x+2}{2(x+1)}=\frac12+\frac1{2(x+1)}.
$$
故 Stieltjes 的常数 $b=1/2$、零端质量 $a=0$，混合测度 $\mu=\tfrac12\delta_1$。留数为 $+1/2$，符合定理41.3。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

直接有 $1/F=(x+1)/x=1+1/x$，所以 $b=1,a=1$ 而 $\mu=0$。$F$ 在零端等于零且右导数非零；倒数正好有 $x=0$ 处的简单极点，不属于 $s>0$ 上的普通原子项。也可借 (40.3) 确认 $\lim_{x\downarrow0}x/F(x)=1$，所以任何 Stieltjes 表示都必须有端点系数一。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

例40.5证明 $x^\alpha$ 完全 Bernstein 且正，定理41.5立即给倒数 $x^{-\alpha}$ 是 Stieltjes。直接令
$C=\int_0^\infty t^{-\alpha}/(1+t)dt$，它有限正：零端幂指数 $-\alpha>-1$，无穷端为 $-\alpha-1<-1$。换元 $s=xt$ 给
$$
 \int_0^\infty\frac{s^{-\alpha}}{x+s}ds=x^{-\alpha}C.
$$
因此可取 $a=b=0$、$\mu(ds)=s^{-\alpha}ds/C$，其 (40.1) 的加权积分恰等于一。两种证明得到相同类型的表示，测度唯一性由命题40.3保证。

</div>


## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

$\widehat{P_a}(\xi)=e^{-a|\xi|}$，乘 Hilbert 乘子 $-i\operatorname{sgn}\xi$ 恰得 $\widehat{Q_a}$。再乘一次该乘子得到 $-e^{-a|\xi|}$（零频点忽略），故 $HP_a=Q_a$、$HQ_a=-P_a$。两者均由 Plancherel 在 $L^2$ 中成立。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

两核的 Fourier 变换绝对值都等于 $e^{-a|\xi|}$（除不影响积分的零频点）。因此

$$
 \|P_a\|_2^2=\|Q_a\|_2^2
 =\frac1{2\pi}\int_{\mathbb R}e^{-2a|\xi|}d\xi
 =\frac1{2\pi a}.
$$

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

在整个谱支持内 $\operatorname{sgn}\xi=1$，故 $\widehat{Hf}=-i\widehat f$，即 $Hf=-if$。同时 $\Pi_+f=f$、$\Pi_-f=0$。再次施加 $H$ 得 $H^2f=(-i)^2f=-f$，这对复值 $L^2$ 输入亦成立，来自乘子与线性性，不要求输入实值。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

由两正规卷积的乘子相乘，

$$
 \big(-i\operatorname{sgn}\xi\big)^2
 e^{-a|\xi|}e^{-b|\xi|}
 =-e^{-(a+b)|\xi|},
$$

即 $-\mathcal P_{a+b}$ 的乘子。若前一个使用 Poisson 乘子，只保留一次 $-i\operatorname{sgn}\xi$，得 $\mathcal Q_{a+b}$ 的乘子，故两式成立。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

实值函数的 Fourier 变换具有共轭对称性，所以正负频率的平方质量相等，且总和给原平方范数。于是 $\|\Pi_+f\|_2^2=\|f\|_2^2/2$。又 $f+iHf=2\Pi_+f$，取二范数平方得 $\|f+iHf\|_2^2=4\|\Pi_+f\|_2^2=2\|f\|_2^2$。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

由 (43.3)，上边界为 $\Pi_+f$，下边界为 $-\Pi_-f$。实值输入的两投影范数平方各为原范数平方的一半，符号负号不影响范数，故两边界能量均为 $\|f\|_2^2/2$。两者之差为 $f$，差的范数平方为 $\|f\|_2^2$。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

$F(x+ia)=1/(x+i(a+1))$，所以由反正切积分，

$$
 \|F(\cdot+ia)\|_2^2
   =\int_{\mathbb R}\frac{dx}{x^2+(a+1)^2}
   =\frac{\pi}{a+1}.
$$

上确界在 $a\downarrow0$ 时趋 $\pi$，故 $\|F\|_{\mathcal H^2}^2=\pi$。边界函数 $g(x)=1/(x+i)$；点态极限显然，由定理43.2也知道 $L^2$ 边界存在且必与该点态极限一致。还可由 $1/(x+i)=-i\int_0^\infty e^{ix\xi-\xi}d\xi$ 直接核对其 Fourier 变换为 $-2\pi i e^{-\xi}\mathbf1_{\{\xi>0\}}$，只具有正频率。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

积分频率限于紧区间，指数函数解析且在任意紧复平面子集上可逐项求导，所以 $F$ 解析。对固定 $a>0$，横线值的 Fourier 变换在 $[-2,-1]$ 为 $e^{-a\xi}$，平方积分有限。但

$$
 \|F(\cdot+ia)\|_2^2
 =\frac1{2\pi}\int_{-2}^{-1}e^{-2a\xi}d\xi
 \ge\frac{e^{2a}}{2\pi}\longrightarrow+\infty.
$$

所以横线二范数虽分别有限，却无统一上界，$F$ 不属于所定义的 Hardy 空间。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

在 $[0,R]$ 上 $|1-e^{-a\xi}|\le a\xi\le aR$。于是 Plancherel 给

$$
 \|F_g(\cdot+ia)-g\|_2^2
 =\frac1{2\pi}\int_0^R |e^{-a\xi}-1|^2|\widehat g(\xi)|^2d\xi
 \le a^2R^2\|g\|_2^2.
$$

取平方根得 $\|F_g(\cdot+ia)-g\|_2\le aR\|g\|_2$。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

令 $h$ 为 $F-G$ 的二范数边界。由定理43.2，$h\in L^2_+$。边界实部相同使 $h$ 纯虚，因此 $h/i$ 为实值 $L^2$ 函数，乘常数不会改变正频率支持。实值函数的 Fourier 变换共轭对称；若负半轴几乎处处为零，正半轴也几乎处处为零，而零频率单点不承载平方质量。故 $h/i=0$、$h=0$。再由 Hardy 表征的唯一性得 $F=G$。

</div>


## 第四十四章习题解答

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

$f(z)=\sum_{n=0}^\infty \rho^n z^n$，因此 (44.1) 给 $\|f\|_{H^2}^2=\sum_{n\ge0}\rho^{2n}=1/(1-\rho^2)$。边界函数 $f^*$ 的 Fourier 展开为 $\sum_{n\ge0}\rho^n e^{in\theta}$，由 Parseval 恒等式，其 $L^2$ 范数平方为同一个级数的和 $1/(1-\rho^2)$，核对一致。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

$a=i/2$、$\overline a=-i/2$、$1-|a|^2=3/4$，所以 (44.6) 给

$$
 f_{\min}(z)=\frac{3/2}{1+(i/2)z},\qquad
 \|f_{\min}\|^2=4(3/4)=3.
$$

在 $z=i/2$ 处，分母为 $1-1/4=3/4$，函数值为二，核对约束。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

取 $d_a(z)=z/(1-z/2)^2$，$a=1/2$。式 (44.7) 给

$$
 \|d_a\|^2=\frac{5/4}{(3/4)^3}=\frac{80}{27},
$$

所以导数泛函的范数为 $\sqrt{80/27}$。由 $f'(a)=\langle f,d_a\rangle$，最小范数解应取 $f_{\min}=d_a/\|d_a\|^2=(27/80)z/(1-z/2)^2$，其导数在 $a$ 处为一。其他具有同样导数的函数与候选之差正交于 $d_a$，故 Pythagoras 恒等式给唯一最小性。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

约束 $f(0)=1$ 强制 Taylor 常数项为一，所以由 (44.1)，$\|f\|^2=1+\sum_{n\ge1}|a_n|^2\ge1$。常函数一还满足 $f(a)=1$，且范数恰为一。只有全部非零次数系数消失时才达到下界，所以解唯一、最小范数为一。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

代入 (44.11) 的 $r=1/2$，得到 $f_{\min}(z)=(3/2)z/(1-z/2)$，其范数平方为 $(1-1/4)/(1/4)=3$。直接展开 $f_{\min}(z)=\sum_{n\ge1}(3/2)(1/2)^{n-1}z^n$，由 (44.1) 计算平方和为 $(9/4)/(1-1/4)=3$，一致。

</div>

## 第四十五章习题解答

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

$f(0)=(-1/4)(1/2)=-1/8$，两个零点的模分别为 $1/4,1/2$，都在半径 $3/4$ 内。由 (45.1)，

$$
 \int\log|f((3/4)e^{i\theta})|\,dm
     =\log(1/8)+\log3+\log(3/2)=\log(9/16).
$$

这也等于两个一次因子各自的圆周平均 $\log(3/4)$ 之和。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

由 (45.3) 得 $N_f(1/2)\le\log2/\log2=1$，所以至多一个零点（计重数）。界能取得：取 $f(z)=-2b_{1/2}(z)$，则 $f(0)=-2(-1/2)=1$，定理45.3给 $\|f\|=2$，并恰有一个零点在 $1/2$ 处。闭圆盘包括其边界，所以这一个零点被计入。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

$b_{1/2}=b_{1/2}\cdot1$，定理45.3给它的范数等于常函数一的范数一。另一方法是

$$
 b_{1/2}(z)=-\tfrac12+\tfrac34\frac{z}{1-z/2}
 =-\tfrac12+\sum_{n\ge1}\tfrac34(1/2)^{n-1}z^n .
$$

系数平方和为 $1/4+(9/16)/(1-1/4)=1$，故范数为一。若 $f(1/2)=0$，由 (45.6) 存在 $g\in H^2$ 使 $f=b_{1/2}g$，且解析除法确定 $g=f/b_{1/2}$ 的可去延拓。等距性给 $\|g\|=\|f\|$。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

按节点顺序 $0,1/2$，公式 (45.9) 给

$$
 e_1(z)=1,\qquad e_2(z)=\frac{\sqrt3}{2}\,\frac{z}{1-z/2}.
$$

$e_1$ 的范数为一，$e_2$ 的系数平方和为 $(3/4)/(1-1/4)=1$。因 $e_2$ 的常数项为零，$\langle e_2,e_1\rangle=0$，故它们确实互相正交且均为单位范数。维数结论由定理45.4保证它们张成 $K_B$。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

$H^2\ominus z^2H^2=\operatorname{span}(1,z)$，这两个单项式正交归一。约束正好固定前两个 Taylor 系数为 $1,2$，所以唯一最小范数函数 $f_{\min}=1+2z$，范数平方为 $1+4=5$。任何其他满足约束的函数都与之相差 $z^2g$（$g\in H^2$），与 $1+2z$ 正交。若 $g\ne0$，则范数平方增加 $\|z^2g\|^2=\|g\|^2>0$，完成唯一性。

</div>


## 第四十六章习题解答

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

各点非零且 $(1-|a_j|)=2^{-j}$，总和为一，故满足 (46.1)。在 (46.4) 中令 $M\to\infty$，利用范数收敛及有限乘积缺一量不超过各缺一量之和，得到 $\|B-B_N\|^2\le2\sum_{j>N}2^{-j}=2^{1-N}$。所求上界为 $2^{(1-N)/2}$。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

代入 (46.2) 得 $\beta_a(z)=(\rho-e^{-it}z)/(1-\rho e^{-it}z)$，相减即 (46.3) 的第一式。在 $|z|\le r$ 时，分子中的 $|1+e^{-it}z|\le1+r$，分母模至少 $1-\rho r\ge1-r$，故得界。若要统一控制 $|z|<1$ 而常数不依赖 $r$，在 $z=a$ 处左边恰为一，而 $1-|a|$ 可任意小，因此不存在这种绝对常数。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

$1-|a_j|=1/(j+1)$ 的和是发散的调和级数尾部。由第四十五章已经证明的非零 $H^2$ 函数零点可和必要条件，不存在这样的非零函数。恒零函数没有有限重数意义的离散零点集合，不受该必要条件约束。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

$\sqrt{1-|a_1|^2}=\sqrt3/2$，$\beta_{1/2}(z)=(1/2-z)/(1-z/2)$。所以
$$
 e_1(z)=\frac{\sqrt3}{2(1-z/2)},\qquad
 e_2(z)=\frac{\sqrt3(1/2-z)}{2(1-z/2)^2}.
$$
第二项在 $z=1/2$ 取零，再生核性质知 $H^2$ 内积 $\langle e_2,e_1\rangle$ 是 $e_2(1/2)$ 乘相应归一化系数，因而为零；两项范数一由再生核范数与 $\beta_{1/2}$ 等距乘法得到。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

仅有零资料时，零函数满足约束且范数零，显然唯一最小。增添 $f(0)=1$ 时，定理46.3 写 $f=Bg$，且 $g(0)=1/B(0)$，其中 $B(0)>0$。Taylor 系数范数平方至少为 $|g(0)|^2$，等号恰当 $g$ 为常数。因此唯一最小解为 $f=B/B(0)$、范数 $1/B(0)$，乘积的等距性保证这些范数与 $g$ 的范数一致。

</div>

## 第四十七章习题解答

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

$h(t)=2+\cos 2t-\sin t$ 的正频率系数分别为 $\widehat h(1)=i/2$、$\widehat h(2)=1/2$，常数项为二。由 (47.3)，$H(z)=2+iz+z^2$，故 $F(z)=\exp(2+iz+z^2)$，$F(0)=e^2$ 且 $\operatorname{Re}(ie^{it})=-\sin t$，边界模吻合。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

对正权重应用严格凹函数 $\log$ 的 Jensen 不等式，
$\int\log w\,d\mu\le\log\int w\,d\mu$。指数函数递增，得 $F(0)\le\int w\,d\mu$。严格凹性的等号条件为 $w$ 几乎处处常数；这一情形由 (47.1) 给同一正实常数函数，确实取等号。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

由 (47.5) 得平方范数为 $(1-0.9)/(1+0.9)=1/19$。对固定 $r=0.9$，$\|v_{r,N}-u_r\|^2=r^{2(N+1)}/(1-r^2)$，趋于零。因 $\|g\|_\infty\le2$，相应乘积误差范数至多 $2\|v_{r,N}-u_r\|\to0$，所以 $\|1-gv_{r,N}\|^2\to1/19$，且每个近似确实是多项式倍数。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

内部零点为 $0,1/2$，利用 $z-1/2=b_{1/2}(z)(1-z/2)$ 与 $2-z=2(1-z/2)$，可取
$$
 I(z)=zb_{1/2}(z),\qquad O(z)=2(1-z/2)^2(1-z).
$$
$O(0)=2>0$，三个一次因子的逆零点均不在开圆盘内，所以 $O$ 是外因子；乘起来恢复原式。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

若 $I(a)=0$，则所有 $pI$ 在 $a$ 处为零；由内部取值泛函连续性，它们的闭包也在 $a$ 为零，因而不包含常数一，非外因子。没有内部零点时，一个容易误以为正确的猜想是“无零点的 $H^2$ 函数必为外因子”；本章的 $S(z)=\exp(-(1+z)/(1-z))$ 无内部零点但 $SH^2$ 是不包含一的闭空间，故反驳了这一猜想。

</div>

## 第四十八章习题解答

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

$\mathcal M$ 的规范基为 $z^3,z^4,z^5,\ldots$；$z\mathcal M$ 的规范基为 $z^4,z^5,\ldots$，故 $W=\mathbb Cz^3$。它是一维，因为这里从 $\mathcal M$ 中减去的是 $z\mathcal M$，而不是从整个 $H^2$ 中减去 $\mathcal M$；后者才产生三维空间 $\operatorname{span}(1,z,z^2)$。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

包含非零常数等价于包含一，再用移位不变性得包含所有单项式，闭性和稠密性给出整个空间。仅包含在原点非零的函数并不足够。取 $0<a<1$ 和 $b_a(z)=(z-a)/(1-az)$，$b_aH^2$ 非零闭且移位不变，含 $b_a$（$b_a(0)=-a\ne0$），但其中所有函数在 $a$ 取零，故不含一。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

由有限零点子空间等式，$IH^2=\{f:f(a)=0\}$。连续取值的再生核 $k_a(z)=1/(1-az)$ 给出 $f(a)=\langle f,k_a\rangle$，故正交补为 $\operatorname{span}(k_a)$，维数一。另一方面，乘 $I$ 等距，将 $H^2\ominus zH^2=\mathbb C$ 映为 $IH^2\ominus zIH^2=\mathbb CI$。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

$I=z^2,O=1-z$ 满足要求。由前章 (47.5) 证明 $1-z$ 是外函数，且 $O(0)=1$，故唯一性给出这个分解。闭包为 $z^2H^2$，从系数描述可知正交补为 $\operatorname{span}(1,z)$。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

取 $t\in[-\pi,\pi]$，对 $1/2\le\rho<1$，
$$
 |1-\rho e^{it}|^2=(1-\rho)^2+2\rho(1-\cos t)\ge c t^2
$$
（某绝对 $c>0$）。故 $|f(\rho e^{it})|^2=|1-\rho e^{it}|^{-1/2}\le c^{-1/4}|t|^{-1/2}$，右侧可积。对 $\rho<1/2$ 则分母模至少 $1/2$，也有统一积分界；第四十四章的径向积分判据给 $f\in H^2$。径向几乎处处边界值为 $(1-e^{it})^{-1/4}$，与 $H^2$ 边界相同（由径向 $L^2$ 子列确认）。

对固定 $r<1$，$u_r(z)=(1-rz)^{1/4}$ 在半径大于一的圆盘全纯，其 Taylor 多项式在闭单位圆盘一致收敛；故乘 $f$ 后在 $H^2$ 中收敛到 $fu_r$。所有 $fu_r$ 属于 $f$ 的循环子空间。边界上 $fu_r\to1$ 几乎处处，且 $|f^*u_r^*|^2\le\sqrt{2}|1-e^{it}|^{-1/2}$，右侧可积。于是支配收敛给 $\|(fu_r)^*-1\|_{L^2}\to0$，亦即 $H^2$ 收敛。循环子空间包含一，从而 $f$ 外性成立。这里没有用 $1/f$ 的有界性单独声称循环性，而实际构造了可逼近的乘积。

</div>

## 第四十九章习题解答

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

两点零重数的共同最小值分别是 $2,2$，最大值分别是 $4,5$，故可取 $D=z^2b_a^2,L=z^4b_a^5$。有限 Blaschke 零约束子空间等式给 $LH^2=IH^2\cap JH^2$。$D$ 内整除两者，故 $IH^2,JH^2\subset DH^2$；由定理49.2 与最大公因子的重数刻画，闭和等于 $DH^2$。注意 $LH^2$ 比两者都小，而 $DH^2$ 比两者都大。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

$c\ge d$ 时 $E_c/E_d=E_{c-d}$ 为内函数，反向若参数严格不等则商无界，故两个整除类全序。最大公内因子取 $E_{\min(c,d)}$，最小公内倍数取 $E_{\max(c,d)}$。较小的参数对应较大的子空间，由 (49.1) 的反序性；相等时两子空间相同。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

在指定基下矩阵各列分别为 $z,z^2,z^3,0$ 的坐标，所以
$$
 [T_I]=\begin{pmatrix}0&0&0&0\\1&0&0&0\\0&1&0&0\\0&0&1&0\end{pmatrix}.
$$
由 (49.5) 以及 $z^4$ 的因子刻画，全部不变子空间为 $\operatorname{span}(z^j,\ldots,z^3)$，维数为 $4-j$，故仅有 $j=2$ 给二维，即 $\mathcal N=\operatorname{span}(z^2,z^3)$。其限制矩阵为 $\begin{pmatrix}0&0\\1&0\end{pmatrix}$。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

内因子 $J$ 的零点只能在 $a,b$ 且重数至多一。按其中的零点集合把相应有限 Blaschke 因子从 $J$ 中剥离，余下内函数（第四十五章的零约束分解和边界内性）。对另一因子 $K$ 同样操作，两余下内函数乘积是模一常数，故各为模一常数。于是 $J$ 只可能是 $1,b_a,b_b,b_ab_b$ 至相位。由 (49.4) 及单 Blaschke 因子的模型空间维数一，得到 $\dim K_I=2$。分类 (49.5) 给两个一维候选 $b_a K_{b_b}$ 和 $b_b K_{b_a}$。它们不同，因为若相等，分别加上 $IH^2$ 得同一 $b_aH^2=b_bH^2$，与 $a\ne b$ 的零条件矛盾。其他两个因子对应整空间和零空间，故不存在第三个一维不变子空间。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

由正交直和 (49.4) 以及乘 $J$ 等距，第二项与 $K_K$ 同维，从而维数相加。对 $c>0$，任意正整数 $n$ 都有 $E_c=(E_{c/n})^n$。$E_{c/n}$ 非恒定内函数，$K_{E_{c/n}}$ 非零；否则 $E_{c/n}H^2=H^2=1H^2$，定理48.1 的唯一性迫使 $E_{c/n}$ 为模一常数。将 (49.4) 迭代 $n-1$ 次，$K_{E_c}$ 含 $n$ 个互相正交的非零子空间 $E_{jc/n}K_{E_{c/n}}$（$0\le j<n$），故维数至少 $n$。因 $n$ 任意，它不能有限维。

</div>
