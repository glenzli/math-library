# 第三十章　同样会被完全吸收，为什么一维和二维要等不同长的时间

一维与二维都会反复把热带回原点，所以只要吸收强度非零，最终都没有剩余。然而这条定性结论没有告诉我们，经过很长一段时间之后还能留下多少。一维的剩余量按时间平方根的倒数衰减，二维却只按对数的倒数衰减。为了把变换域中看到的幂次真正读成时间尾，我们要用到剩余热量的单调性；仅把变换中的参数换成时间倒数，常数乃至点态结论都可能错。

## 30.1　从低频读数回推单调函数

**引理 30.1（本章使用的单调密度 Tauber 形式）。** 设 $f\ge0$ 局部可积、最终非增，$H(\mu)=\int_0^\infty e^{-\mu t} f(t)\,dt$ 低频处有限。若
$$
 H(\mu)\sim C\mu^{-\rho}L(1/\mu),\quad C>0,\quad \rho>0,
$$
其中 $L$ 最终为正且固定 $\lambda>0$ 时 $L(\lambda t)/L(t)\to1$，则
$$
                 f(t)\sim \frac{C}{\Gamma(\rho)}t^{\rho-1}L(t).
\tag{30.1}
$$

**证明。** 使用本库《量纲分析》第二十四章的正测度 Laplace–Stieltjes 逆向结论，运用于 $f(t)\,dt$，得到 $U(t)=\int_0^t f(v)\,dv\sim C t^\rho L(t)/\Gamma(1+\rho)$。为说明这一步没有暗中对余项求导，再直接做单调夹逼：对固定 $\lambda>1$，$f(t)$ 夹在 $[t,\lambda t]$ 和 $[t/\lambda,t]$ 的平均值之间。除以 $U(t)/t$，两侧极限分别为 $(\lambda^\rho-1)/(\lambda-1)$ 和 $(1-\lambda^{-\rho})/(1-\lambda^{-1})$。令 $\lambda\downarrow1$ 后都趋于 $\rho$，故 $f(t)\sim\rho U(t)/t$，由 Gamma 递推得结论。$\square$

## 30.2　一个有限的起点校正，与发散的分母

**定理 30.2（一维和二维剩余质量的精确主项）。** 固定 $q,\kappa>0$ 与起点 $x$。在[第二十九章](29_single_site_heat_sink_and_survival_resolvent.md)的模型中，
$$
 \begin{aligned}
 d=1:\quad S_x(t)&\sim
     \frac{2\sqrt{\kappa}}{\sqrt\pi}\big(q^{-1}+D(x)\big)t^{-1/2},
       &D(x)&=\frac{|x|}{2\kappa},\\
 d=2:\quad S_x(t)&\sim
     4\pi\kappa\big(q^{-1}+D(x)\big)(\log t)^{-1}.
 \end{aligned}
\tag{30.2}
$$
对数中的时间使用固定单位；以 $\log(\kappa t)$ 替换不改等价主项。

**证明。** 根据 (29.2)，
$$
       \widehat S_x(\mu)
 =\frac{q^{-1}+D_\mu(x)}{\mu(q^{-1}+G_\mu(0))}.
$$
分子趋于正常数 $q^{-1}+D(x)$。在 $d=1$，式 (28.5) 给 $G_\mu(0)\sim[2\sqrt{\kappa\mu}]^{-1}$，故 $\widehat S_x(\mu)\sim 2\sqrt\kappa(q^{-1}+D(x))\mu^{-1/2}$。取引理的 $\rho=1/2$, $L=1$，得到第一条；$D(x)$ 的一维值见练习29.3。在 $d=2$，$G_\mu(0)\sim(4\pi\kappa)^{-1}\log(1/\mu)$，故取 $\rho=1$、$L(t)=1/\log t$（只需在 $t>e$ 定义此表达式），得到第二条。两次应用均合法，因为 $S_x$ 非负、非增，且变换被 $1/\mu$ 控制。$\square$

二维的慢变项使尾长得惊人。吸收最终几乎必然发生，但平均吸收时间仍可为无穷；这不是简单地从有无最终余量就能判断的。

## 30.3　把热汇变成一到达就完全吸收

若一到原点就完全吸收，则从 $x\ne0$ 出发的剩余量是 $\mathbb P_x(T_0>t)$。练习29.5给出变换
$$
 \int_0^\infty e^{-\mu t}\mathbb P_x(T_0>t)\,dt
          =\frac{D_\mu(x)}{\mu G_\mu(0)} .
\tag{30.3}
$$
此时 $D(x)>0$，故同一论证给出 (30.2) 中去掉 $q^{-1}$ 的两个主项。若从原点出发，则 $T_0=0$，剩余量恒为零，不能把零常数强写成带 $\sim$ 的正主项。这一段从新的变换直接推导，而不是不加说明地交换“吸收强度无穷”和“时间无穷”两重极限。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　各个参数怎样进入一维常数？** 一维取 $\kappa=2,q=4$，分别求从 $x=0$ 与从 $x=3$ 出发时 $\sqrt t\,S_x(t)$ 的极限。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　平面上只差一个格点。** 二维从原点的一个近邻出发，若首次到达便完全吸收，求 $\log t\,\mathbb P_x(T_0>t)$ 的极限。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　几乎必然完成，不等于平均完成时间有限。** 证明固定 $q>0$ 时一维和二维的随机吸收时间几乎处处有限，但均值无穷。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　近邻和原点的二维尾比值。** 二维固定 $q,\kappa>0$，求近邻起点与原点起点的两个剩余量之比在 $t\to\infty$ 的极限。这个结论是否要求在所有有限时间比值都相等？

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　三维趋于正余量的速度。** 用式 (28.6) 及从 (29.3) 得到的 $D(x)-D_\mu(x)=O(\mu)$，证明在 $d=3$ 时
$$
 S_x(t)-S_x(\infty)\sim
    2(4\pi\kappa)^{-3/2}\frac{q^{-1}+D(x)}{(q^{-1}+G_0(0))^2}\,t^{-1/2}.
$$
请先解释 Green 差的 $O(\mu)$ 界，再对非负单调的余量应用引理。

</div>

[查看本章题解](SOLUTIONS.md#第三十章)
