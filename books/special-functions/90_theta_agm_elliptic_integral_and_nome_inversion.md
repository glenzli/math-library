# 第九十章 Theta 算术几何平均、椭圆积分与实 nome 反演

第48章由积分不变量证明完全椭圆积分等于算术几何平均的倒数；第88章则建立了三个 theta 常数的倍换关系。将这两套公式放在一起，能够把椭圆积分直接识别成 theta 常数，并证明给定椭圆参数时唯一的实 nome 由两个互补积分之比精确决定。这不是一个形式上的变量替换：我们还会证明实参数范围和唯一性，并解释怎样用级数尾界形成数值证书。

## 90.1 参数约定与正实 theta 常数

为了与第48、49章模数 $k$ 区分，本章采用参数 $m=k^2$。定义第一、第二类完全积分
$$
\begin{aligned}
\mathsf K(m)&=K(\sqrt m)=\int_0^{\pi/2}(1-m\sin^2\theta)^{-1/2}d\theta,\\
\mathsf E(m)&=E(\sqrt m)=\int_0^{\pi/2}(1-m\sin^2\theta)^{1/2}d\theta.
\end{aligned}
$$
当前先取 $0<m<1$。由第48章的算术几何平均公式，
$$
\mathsf K(m)=\frac{\pi}{2\operatorname{AGM}(1,\sqrt{1-m})}.
$$
写 $\tau=it$、$t>0$，$q=e^{-\pi t}$，并令 $A(t)=\theta_3(it)^2$、$B(t)=\theta_4(it)^2$。三重积保证 theta 常数在纯虚正轴均为正；$\theta_2(it)>0$ 亦可直接由其正项级数看出。由四次恒等式，$A>B>0$，而 $m(t)=\lambda(it)$ 位于 $(0,1)$，满足
$$
\sqrt{1-m(t)}=\frac{B(t)}{A(t)}.
$$
此处平方根取实正值，而不是形式上的某个复分支。

## 90.2 倍换与 AGM 的完全识别

第88章证明的倍换给出
$$
\frac{A(t)+B(t)}2=A(2t).
$$
再将 $\theta_3(it)^2=X+Y$、$\theta_4(it)^2=X-Y$（$X=\theta_3(2it)^2$、$Y=\theta_2(2it)^2$）相乘，并对 $2it$ 使用四次恒等式，
$$
A(t)B(t)=X^2-Y^2=\theta_4(2it)^4=B(2t)^2.
$$
因 $B(2t)>0$，得到 geometric mean $\sqrt{A(t)B(t)}=B(2t)$。于是从 $(A(t),B(t))$ 出发的 AGM 第 $n$ 次迭代恰是 $(A(2^nt),B(2^nt))$。

随着 $n\to\infty$，$q_n=e^{-\pi2^nt}\to0$，theta 级数的两尾趋零（例如用 $\sum_{j\ge1}q_n^{j^2}\le q_n/(1-q_n)$）。所以 $A(2^nt),B(2^nt)\to1$，即
$$
\operatorname{AGM}(A(t),B(t))=1 .
$$
AGM 的正齐次性来自每次迭代同时乘同一正因子。再用上节的比例式，
$$
\operatorname{AGM}(1,\sqrt{1-m(t)})=\frac1{A(t)}.
$$
从而得到第一个 theta–椭圆积分恒等式
$$
\boxed{\mathsf K(m(t))=\frac\pi2\theta_3(it)^2.}
$$
这里没有使用模函数的反演公式作为输入，反演正是下面要证明的内容。

## 90.3 互补积分与唯一实 nome

第88章的 Poisson 变换给出 $\lambda(i/t)=1-\lambda(it)$ 及 $\theta_3(i/t)=\sqrt t\,\theta_3(it)$。对参数 $i/t$ 用上一节，得到
$$
\mathsf K(1-m(t))=\frac\pi2\theta_3(i/t)^2=t\,\mathsf K(m(t)).
$$
因此
$$
\frac{\mathsf K(1-m(t))}{\mathsf K(m(t))}=t.
$$

**定理（实 nome 反演）。** 函数 $t\mapsto m(t)=\lambda(it)$ 从 $(0,\infty)$ 严格递减双射到 $(0,1)$，其逆函数为
$$
t(m)=\frac{\mathsf K(1-m)}{\mathsf K(m)},\qquad
q(m)=e^{-\pi t(m)} .
$$

证明：由被积函数严格随 $m$ 增大，$\mathsf K(m)$ 在 $(0,1)$ 严格递增连续；在 $m\downarrow0$ 时趋于 $\pi/2$（用固定的有界可积控制函数），在 $m\uparrow1$ 时趋于无穷（由单调收敛，极限函数为 $1/\cos\theta$，积分发散）。所以定义 $T(m)=\mathsf K(1-m)/\mathsf K(m)$ 后，分子严格递减、分母严格递增且均正，$T$ 连续严格递减，从无穷到零。于是 $T$ 为双射；已有 $T(m(t))=t$，故 $m(t)=T^{-1}(t)$，严格递减双射及其逆式均成立。证毕。

等价地，
$$
\begin{aligned}
\sqrt m&=\frac{\theta_2(it(m))^2}{\theta_3(it(m))^2},\\
\sqrt{1-m}&=\frac{\theta_4(it(m))^2}{\theta_3(it(m))^2},\\
\mathsf K(m)&=\frac\pi2\theta_3(it(m))^2.
\end{aligned}
$$
特别 $m=1/2$ 时两个互补积分相等，$t=1$，$q=e^{-\pi}$。原来两个实完全积分的比，被精确地转化为模 $\lambda$ 的逆坐标；这条实公式并不是说整个复平面去掉 $0,1$ 后存在单值全局逆（上一章的轨道分类正说明了多值现象）。

## 90.4 实 Landen 参数及 nome 平方

利用倍换的 $X,Y$，
$$
\sqrt{m(2t)}=\frac{Y}{X}=\frac{A(t)-B(t)}{A(t)+B(t)}
=\frac{1-\sqrt{1-m(t)}}{1+\sqrt{1-m(t)}}.
$$
记
$$
m_1=\left(\frac{1-\sqrt{1-m}}{1+\sqrt{1-m}}\right)^2 .
$$
则 $m_1=m(2t(m))$，$q(m_1)=q(m)^2$。同时 $A(2t)=(A+B)/2$ 给出
$$
\mathsf K(m_1)=\frac{1+\sqrt{1-m}}2\,\mathsf K(m)
$$
与第48章的 AGM 公式完全一致。由于 $m_1<m$ 而且 nome 被直接平方，反复下降倍换使参数极快趋零。精确参数关系可以避免从旧参数近一处直接展开幂级数的问题；也可以先用互补变换 $m\mapsto1-m$ 使对应 $t$ 变为 $1/t$。

## 90.5 级数尾界及尖点的逆展开

对于 $0<q<1$，定义 $S_N(q)=1+2\sum_{n=1}^N q^{n^2}$。因为对于 $n=N+1+j$、$j\ge0$ 有
$$
n^2\ge(N+1)^2+(2N+3)j
$$
（差为 $j(j-1)\ge0$），所以
$$
0\le\theta_3(it)-S_N(q)\le\frac{2q^{(N+1)^2}}{1-q^{2N+3}}.
$$
将 $S_N$ 与其尾上界同时平方再乘 $\pi/2$，给出 $\mathsf K(m(t))$ 的严格上下界。对于 $\theta_2(it)=2q^{1/4}\sum_{n\ge0}q^{n(n+1)}$，从第 $N+1$ 项开始相邻指数差至少 $2N+4$，得尾界 $2q^{1/4+(N+1)(N+2)}/(1-q^{2N+4})$。因此用两个正项级数的下上界，可对 $\lambda(it)=\theta_2^4/\theta_3^4$ 构造有效夹逼。此处只给数学运算误差证书；实际浮点实现还应把舍入误差向外包围。

第88章尖点展开 $m=16q-128q^2+704q^3+O(q^4)$，解析逆函数定理给 $q$ 在 $m=0$ 附近有解析逆。代入 $q=a_1m+a_2m^2+a_3m^3+O(m^4)$ 逐阶比较得
$$
q(m)=\frac m{16}+\frac{m^2}{32}+\frac{21m^3}{1024}+O(m^4).
$$
所以 $t(m)=\pi^{-1}\log(16/m)+O(m)$ 在小参数端成立。下一章将由微分恒等式独立建立精确导数，以及这一逆坐标满足的复 Schwarzian 方程。

## 习题

<div data-mb-exercise="ch90-ex01">

由 theta 倍换及四次恒等式，严格证明 $(A(t),B(t))$ 的 AGM 迭代，并说明极限及平方根符号。

</div>
<div data-mb-exercise="ch90-ex02">

证明两个互补积分的 theta 公式，继而证明实 nome 的反演和唯一性，包括 $m\to0,1$ 的端点。

</div>
<div data-mb-exercise="ch90-ex03">

推导 Landen 下降参数 $m_1$、积分变换及 nome 平方关系，说明为什么 $m_1<m$。

</div>
<div data-mb-exercise="ch90-ex04">

分别推导 theta₃、theta₂ 的级数尾界，并写出截断和给出的 $\lambda$ 双边数值夹逼。

</div>
<div data-mb-exercise="ch90-ex05">

从 $m(q)=16q-128q^2+704q^3+O(q^4)$ 求逆到三次项，再推出小参数 $t$ 的对数首项。

</div>

[本章习题解答](SOLUTIONS.md#第九十章)
