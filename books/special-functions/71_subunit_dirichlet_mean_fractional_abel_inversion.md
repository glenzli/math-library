# 第七十一章　小于一的总形状与 Dirichlet 均值的分数 Abel 反演

上一章的 Cauchy 反演要求总形状 $B=1$，因为只有这时虚部核是 Poisson 逼近恒等核。若 $0<B<1$，复变换的边界虚部仍能写成闭式，却不再是密度本身，而是密度或分布的分数积分。本章用两个互补阶的积分恢复概率尾部。边界公式首先针对任意紧支撑概率测度建立，这样可以看清原子和连续部分都如何参与反演，然后再代入 Dirichlet 特有的乘积形式。

## 71.1 广义 Cauchy 变换和右侧分数积分

设 $\mu$ 是支撑于实紧区间 $[a,b]$ 的概率测度，$0<B<1$，用主值幂定义 $G_B(z)=\int(z-x)^{-B}\,d\mu(x)$。不先假定 $\mu$ 有密度。对于任一有界区间 $J$，

$$
\int_J\!\int |t-x|^{-B}d\mu(x)dt<\infty,
$$

因为内核在对角线附近的奇性指数小于一，与 $x$ 的紧支撑联合保证 $\int_J|t-x|^{-B}dt$ 一致有界。故对几乎每个 $t$，$\int|t-x|^{-B}d\mu(x)<\infty$，特别地 $\mu(\{t\})=0$。对这些 $t$，利用 $|(t+i\eta-x)^{-B}|\le |t-x|^{-B}$ 和支配收敛，得到

$$
G_B(t+i0)=\int_{x<t}(t-x)^{-B}d\mu(x)+e^{-i\pi B}\int_{x>t}(x-t)^{-B}d\mu(x).
$$

令 $H_B(t)=\int_{(t,b]}(x-t)^{-B}d\mu(x)$（允许在个别点为无穷，空集积分为零）。因此对几乎每个 $t$，

$$
-\operatorname{Im}G_B(t+i0)=\sin(\pi B)\,H_B(t).
$$

注意 $H_B$ 看见 $t$ 右侧的全部质量，而不只是位置 $t$ 附近的质量。这与 $B=1$ 的点态密度反演不同。

## 71.2 互补阶积分的合成恒等式

取任意 $y\in[a,b)$。因被积函数非负，Tonelli 定理允许交换两次积分：

$$
\begin{aligned}
\int_y^b(t-y)^{B-1}H_B(t)dt
&=\int_{(y,b]}\left[\int_y^x(t-y)^{B-1}(x-t)^{-B}dt\right]d\mu(x)\\
&=\mathrm B(B,1-B)\,\mu((y,b]).
\end{aligned}
$$

内层积分作 $s=(t-y)/(x-y)$，两个幂因子的尺度指数与 $dt$ 正好抵消，剩下 $\int_0^1 s^{B-1}(1-s)^{-B}ds$，即所写的 Beta 常数。因为 $0<B<1$，两端都可积。结合 Euler 反射公式，有

$$
\mu((y,b])=\frac{\sin(\pi B)}{\pi}\int_y^b(t-y)^{B-1}H_B(t)dt
=-\frac1\pi\int_y^b(t-y)^{B-1}\operatorname{Im}G_B(t+i0)\,dt .
$$

这是右侧分数 Abel 反演。边界值只需几乎处处存在，因为积分对零集上的选择不敏感；Tonelli 计算同时证明右侧积分有限。公式恢复严格右尾 $\mu((y,b])$，即便 $y$ 本身有原子也不会把这份质量算入。若 $\mu$ 无原子，自然等于通常意义的连续尾概率。

## 71.3 代入 Dirichlet 的乘积边界

考虑第70章中实数相异节点 $x_1<\cdots<x_r$、$r\ge2$、各形状 $\beta_i>0$，现在 $B=\sum_i\beta_i\in(0,1)$。记 $b(t)=\sum_{x_i>t}\beta_i$，$P(t)=\prod_i|t-x_i|^{-\beta_i}$。利用前章已证明对任意 $B>0$ 成立的乘积变换及其上半平面边界，

$$
-\operatorname{Im}G_B(t+i0)=\sin(\pi b(t))P(t).
$$

于是任意 $y\in[x_1,x_r)$ 的概率尾部可由单变量积分计算：

$$
\boxed{\mathbb P(X>y)=\frac1\pi\int_y^{x_r}(t-y)^{B-1}\sin(\pi b(t))\prod_i|t-x_i|^{-\beta_i}\,dt.}
$$

这里 $0\le b(t)\le B<1$ 保证正弦非负。对非下限的节点，奇性为 $|t-x_i|^{-\beta_i}$，因 $\beta_i<B<1$ 可积；若下限恰为节点，乘积与核合成指数为 $B-1-\beta_i>-1$（因为至少有另一个正形状），仍可积。下限非节点时仅有 $(t-y)^{B-1}$ 的可积奇性。这些条件有助于实现可靠的数值积分：应在各个节点处切分，再分别消除端点幂奇性，而不是用未区分节点的等距网格。

由第70章的绝对连续性，取 $y=x_1$ 给右尾一；当 $y=x_r$ 则尾为零（规定空积分为零）。因此上述公式无需另外调整归一化。

## 71.4 两点形状的独立检验

取两个节点 $a<b$，形状 $\alpha,\beta>0$、$B=\alpha+\beta<1$。在 $a<y<b$，尾公式为

$$
\mathbb P(X>y)=\frac{\sin(\pi\beta)}{\pi}\int_y^b(t-y)^{B-1}(t-a)^{-\alpha}(b-t)^{-\beta}dt.
$$

设 $L=b-a$、$s=(b-y)/L\in(0,1)$。直接由 Beta 权重，$Y=(b-X)/L\sim\operatorname{Beta}(\alpha,\beta)$，所以 $\mathbb P(X>y)=\mathbb P(Y<s)$，其表达为 $\mathrm B(\alpha,\beta)^{-1}\int_0^s v^{\alpha-1}(1-v)^{\beta-1}dv$。现核对两种积分的确相等，而不仅仅引用共同概率解释。

在尾积分中作 $u=(b-t)/(b-y)$，则

$$
\mathbb P(X>y)=\frac{\sin(\pi\beta)}{\pi}s^\alpha
\int_0^1 (1-u)^{B-1}u^{-\beta}(1-su)^{-\alpha}du .
$$

展开最后的幂函数（$0<s<1$，正项级数），逐项应用 Beta 积分。记 $(c)_k=c(c+1)\cdots(c+k-1)$、$(c)_0=1$，得到

$$
\frac{\sin(\pi\beta)}{\pi}s^\alpha \mathrm B(1-\beta,B)
\sum_{k\ge0}\frac{(\alpha)_k(1-\beta)_k}{(1+\alpha)_k k!}s^k.
$$

其中 $1-\beta+B=1+\alpha$。由 Gamma 反射公式及递推，

$$
\frac{\sin(\pi\beta)}{\pi}\mathrm B(1-\beta,B)=\frac1{\alpha\mathrm B(\alpha,\beta)}.
$$

又 $(\alpha)_k/(1+\alpha)_k=\alpha/(\alpha+k)$，故上式为

$$
\frac1{\mathrm B(\alpha,\beta)}
\sum_{k\ge0}\frac{(1-\beta)_k s^{\alpha+k}}{k!(\alpha+k)}.
$$

这正是将 $(1-v)^{\beta-1}$ 展开后直接对 Beta 尾积分逐项积分的结果。因而两者独立一致。

## 71.5 习题

<div data-mb-exercise="ch71-ex01">

证明 $0<B<1$ 时内核对角奇性在有限实区间上的二重积分有限，严格导出几乎处处的上半平面边界虚部公式。

</div>

<div data-mb-exercise="ch71-ex02">

在未知密度的紧支撑概率测度情形中推导互补阶 Abel 积分公式，说明端点原子如何计入或排除。

</div>

<div data-mb-exercise="ch71-ex03">

将 Dirichlet 乘积边界代入反演式，验证每个节点及下限处的可积性，并核查两端尾概率。

</div>

<div data-mb-exercise="ch71-ex04">

对两个节点的情形用变量代换、Beta 积分及正项级数证明回到正确 Beta 尾积分，显式核对所有常数。

</div>

<div data-mb-exercise="ch71-ex05">

考虑单点原子 $\mu=\delta_c$（$a\le c\le b$）。求 $G_B$ 的虚部和分数积分反演，特别检查 $y=c$ 的尾概率；说明为什么本章一般反演同样适用于有原子的分布。

</div>

[本章习题解答](SOLUTIONS.md#第七十一章)
