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
