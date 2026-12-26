# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 对满足同一端点条件的 $u,v$，在端点 $e$ 有

$$
u(e)\overline{(pv')(e)}-(pu')(e)\overline{v(e)}
=h_e u(e)\overline{v(e)}-h_e u(e)\overline{v(e)}=0.
$$

对特征函数以 $\overline u$ 乘方程并分部积分，得

$$
\lambda\int_a^b w|u|^2\,dx
=\int_a^b(p|u'|^2+q|u|^2)\,dx+h_a|u(a)|^2-h_b|u(b)|^2.
$$

符号来自 $-[pu'\overline u]_a^b$，左端项为正，右端项为负。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 此时 $\lambda\int_0^\pi|u|^2=\int_0^\pi|u'|^2$，因为左端 $u=0$、右端 $u'=0$，两个端点都不留边界项。非零解不可能是常数，故右端严格为正，$\lambda>0$。令 $\omega=\sqrt\lambda$。左端条件给出 $u=C\sin(\omega x)$，其中 $C\ne0$。右端导数为 $C\omega\cos(\omega\pi)$，所以 $\omega=n+1/2$，其中 $n=0,1,2,\ldots$。反过来，这些参数和函数都满足方程及两端条件。特征值为 $(n+1/2)^2$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 方程化为 $-u''=(4\lambda-2)u$。由两端 Dirichlet 下的分部积分，对非零解有 $(4\lambda-2)\int_0^1|u|^2=\int_0^1|u'|^2>0$。左端条件给正弦解，右端条件要求 $\sqrt{4\lambda-2}=n\pi$，其中 $n\ge1$。因此

$$
\lambda_n=\frac{n^2\pi^2+2}{4},\qquad
u_n(x)=\frac1{\sqrt2}\sin(n\pi x).
$$

确实 $\int_0^1 4|u_n|^2\,dx=2\int_0^1\sin^2(n\pi x)\,dx=1$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 若 $u(x_0)=0$，由简单性知 $u'(x_0)\ne0$。差商 $u(x)/(x-x_0)$ 在 $x\to x_0$ 时趋于 $u'(x_0)$，因此在零点左右具有同一个非零符号。乘回 $x-x_0$ 后，$u$ 在两侧符号相反。

设 $v$ 与正特征函数 $u$ 属于不同特征值。由定理 1.3，$\int_a^b wuv\,dx=0$。若 $v$ 在内部非负且非零，由连续性它在某个内部开区间上为正，$wuv$ 在这一区间也为正，故积分严格为正。如果 $v$ 在内部非正且非零，同样得到严格负积分。两种可能均被排除，所以 $v$ 在内部取正值也取负值。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 分部积分仍可用，给出 $-\lambda\int_0^\pi|u|^2=\int_0^\pi|u'|^2$，故 $\lambda$ 为负实数。令 $\omega=\sqrt{-\lambda}$，方程为 $u''+\omega^2u=0$。两端 Dirichlet 条件给出 $\omega=n$、$u=C\sin(nx)$，其中 $n\ge1$。因此全部特征值是 $-n^2$，向下无界。这里 $\int w|u|^2$ 为负，既不能作为范数平方，也不能在 (1.3) 中以保持原不等式方向的方式除去。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 令 $\kappa=\sqrt{-\lambda}>0$。归一解满足 $u''=\kappa^2u$、$u(a)=0$、$u'(a)=1$，所以

$$
u_\lambda(x)=\frac{\sinh(\kappa(x-a))}{\kappa},\qquad z_\lambda(x)=\cosh(\kappa(x-a)).
$$

通量严格为正，且 $u_\lambda(x)\ge0$。相位从零出发，连续地取

$$
\theta_\lambda(x)=\arctan\left(\frac{\tanh(\kappa(x-a))}{\kappa}\right)\in[0,\pi/2).
$$

因此它在 $b$ 不到 $\pi$。当 $\lambda=0$，有 $u_0=x-a$ 和 $z_0=1$，相位为 $\arctan(x-a)$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 新问题在参数 $\lambda$ 下的 $Q$ 为 $\lambda w-q-Cw=(\lambda-C)w-q$，就是旧问题在参数 $\lambda-C$ 下的 $Q$。归一条件没有改变，故相位满足 $\theta^{\mathrm{new}}_\lambda(x)=\theta^{\mathrm{old}}_{\lambda-C}(x)$。因此 $\lambda^{\mathrm{new}}_n=\lambda^{\mathrm{old}}_n+C$。在这对相应的特征值下，微分方程和端点条件都相同，所以每个特征空间保持相同。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 记 $\theta_i$ 为势 $q_i$ 在同一 $\lambda$ 下的相位。令 $D=\theta_1-\theta_2$。按命题 2.2 的角度积分分解，

$$
D'=c(x)D+(q_2-q_1)\sin^2\theta_2,\qquad D(a)=0,
$$

其中 $c$ 连续。非齐次项非负，积分因子立即给出 $D(b)\ge0$。若 $q_2-q_1$ 在某开区间上严格为正，$\sin\theta_2$ 不能在该区间恒为零，否则归一解 $u$ 在该区间恒零，由引理 1.1 它将处处为零。故被积的非齐次项在某个子区间严格为正，$D(b)>0$。

代 $\lambda=\lambda_n(q_2)$，有 $\theta_2(b)=n\pi$，而 $\theta_1(b)\ge n\pi$。因左端势 $q_1$ 的右端相位随 $\lambda$ 严格递增，其达到 $n\pi$ 的参数必满足 $\lambda_n(q_1)\le\lambda_n(q_2)$。若相位不等式严格，参数不等式也严格。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 令 $r=\theta_\Lambda(b)/\pi>0$。由定理 2.3 与参数严格单调，$\lambda_n<\Lambda$ 当且仅当正整数 $n<r$，所以严格计数为 $\lceil r\rceil-1$。非严格计数对应 $n\le r$，所以等于 $\lfloor r\rfloor$。当 $r=5/2$，两个计数都是 $2$；当 $r=3$，严格计数为 $2$，非严格计数为 $3$，差别来自 $\Lambda$ 恰等于第三个特征值。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 令 $m=\min q$、$M=\max q$。用练习 2.3 对两条势的比较 $m\le q\le M$ 得 $\lambda_n(m)\le\lambda_n(q)\le\lambda_n(M)$。因为 $w=1$，由练习 2.2 的常势平移关系和例 2.4 的常系数谱，有

$$
\lambda_n(m)=m+\left(\frac{n\pi}{b-a}\right)^2,
\qquad
\lambda_n(M)=M+\left(\frac{n\pi}{b-a}\right)^2.
$$

若 $q$ 非常值，连续性使 $q>m$ 在某个开区间上成立，也使 $q<M$ 在某个开区间上成立。由练习 2.3 的严格情形，上下两个界都严格。

</div>
