# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 由定义 1.1，新权重满足 $e^{-\beta(E_i+c)}=e^{-\beta c}e^{-\beta E_i}$。把公共因子从有限和中提出，再在概率的分子和分母中约去，得到

$$
Z_c(\beta)=e^{-\beta c}Z(\beta),\qquad
p_{c,i}(\beta)=p_i(\beta)\quad (i\in I).
$$

由定义 1.2 和 $\sum_i p_i=1$，新均值为

$$
U_c(\beta)=\sum_{i\in I}p_i(\beta)(E_i+c)=U(\beta)+c.
$$

每个状态的能量和均值都加了同一个 $c$，所以能量对均值的偏差不变：

$$
V_c(\beta)=\sum_{i\in I}p_i(\beta)\bigl(E_i+c-(U(\beta)+c)\bigr)^2
=V(\beta).
$$

在例题 1.9 中取 $c=\varepsilon$。用该例的 $t=e^{-\beta\varepsilon}$，得到 $Z_c=tZ=1+t+t^2\to 1$。虽然原来的 $Z$ 趋于 $+\infty$，各状态的概率在每个 $\beta$ 下都没有改变，极限仍是按 $-1,0,1$ 排列的 $(1,0,0)$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 在 $\beta=\log 2$ 时，按定义 1.1，四个状态的权重依次为 $1,1,1/2,1/4$。因此

$$
Z=\frac{11}{4},\qquad (p_a,p_b,p_c,p_d)=\frac{1}{11}(4,4,2,1).
$$

定义 1.2 给出

$$
U=\frac{2}{11}\cdot 1+\frac{1}{11}\cdot 2=\frac{4}{11},
\qquad
\sum_{i\in I}p_iE_i^2=\frac{2}{11}\cdot 1+\frac{1}{11}\cdot 4=\frac{6}{11}.
$$

由方差展开式，$V=6/11-(4/11)^2=50/121$。原模型零能级的总概率是 $p_a+p_b=8/11$。删去一个零能状态后，剩下的权重和为 $1+1/2+1/4=7/4$，所以零能级总概率改为 $4/7$，并没有保持不变。

原模型的最低能级是 $0$，简并度为 $2$。由命题 1.7，$\beta\to+\infty$ 时，按 $a,b,c,d$ 排列的概率向量趋于 $(1/2,1/2,0,0)$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 由例题 1.8，记高能级概率为 $q(\beta)$，则

$$
q(\beta)=\frac{s e^{-\beta\Delta}}{r+s e^{-\beta\Delta}},\qquad
V(\beta)=\Delta^2\left(\frac14-\left(q(\beta)-\frac12\right)^2\right).
$$

因为两个能量值不同，命题 1.4 给出 $U$ 严格下降；又因为 $U=\Delta q$、$\Delta>0$，$q$ 也严格下降。它从 $q(0)=s/(r+s)$ 降向零。由上面的平方形式，最大化 $V$ 就是使 $q$ 到 $1/2$ 的距离最小。

若 $s\le r$，则 $q(0)\le 1/2$。任意 $\beta>0$ 都使 $q$ 比 $q(0)$ 更小，因而离 $1/2$ 更远。此时最大值为 $\Delta^2rs/(r+s)^2$，仅在 $\beta=0$ 取到；方差在整个参数区间上严格下降。

若 $s>r$，则 $q(0)>1/2$。方程 $q(\beta)=1/2$ 等价于 $s e^{-\beta\Delta}=r$，唯一的解是

$$
\beta_*=\frac{\log(s/r)}{\Delta}>0.
$$

所以最大值为 $\Delta^2/4$，仅在 $\beta_*$ 取到。在 $[0,\beta_*]$ 上，$q$ 严格下降并接近 $1/2$，方差严格上升；在 $[\beta_*,+\infty)$ 上，$q$ 严格下降并远离 $1/2$，方差严格下降。前一段区间上，平均能量严格下降而方差严格上升。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** （1）有至少两个不同能级时，充要条件是 $e_1<u\le U(0)$。由定义 1.1、1.2，$U$ 是连续函数：各概率是连续函数之商，且分母 $Z$ 处处为正。由命题 1.4，$U$ 在 $[0,+\infty)$ 上严格下降；由命题 1.7，它趋于 $e_1$。对每个有限 $\beta$，还有

$$
U(\beta)-e_1=\sum_{i\in I}p_i(\beta)(E_i-e_1)>0,
$$

因为每一项都非负，至少有一个 $E_i>e_1$ 的状态具有正概率。这证明了条件的必要性。

反过来，若 $u=U(0)$，取 $\beta=0$。若 $e_1<u<U(0)$，由极限可取有限的 $B>0$，使 $U(B)<u$。由于 $U$ 在 $[0,B]$ 上连续，介值定理给出一个 $\beta\in(0,B)$ 使 $U(\beta)=u$。两种情形的解都由严格单调性保证唯一。若只有一个能级，命题 1.4 给出 $U(\beta)=e_1$ 恒成立，所以 $u=e_1$ 时每个 $\beta\ge 0$ 都是解，$u\ne e_1$ 时无解。

（2）对定义 1.1 中的概率用商法则，再用命题 1.3 的 $Z'/Z=-U$，得到

$$
p_i'(\beta)
=p_i(\beta)\left(-E_i-\frac{Z'(\beta)}{Z(\beta)}\right)
=p_i(\beta)\bigl(U(\beta)-E_i\bigr).
$$

若 $e_1<E_i<U(0)$，由（1）存在唯一的 $\beta_*>0$ 使 $U(\beta_*)=E_i$。$U$ 严格下降，所以在 $\beta_*$ 左侧有 $U(\beta)>E_i$，在其右侧有 $U(\beta)<E_i$。由于 $p_i>0$，导数在左侧为正、右侧为负。对两侧各自的有限子区间应用中值定理，得到 $p_i$ 在 $[0,\beta_*]$ 上严格增加，在 $[\beta_*,+\infty)$ 上严格减少。因此它恰在 $\beta_*$ 达到最大值。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 记 $d_k=e_k-e_1$，则 $d_1=0$，$d_2=\delta$，而 $k\ge 3$ 时有 $d_k>\delta$。沿用命题 1.7 证明中的分母，

$$
D(\beta)=g_1+\sum_{k=2}^m g_k e^{-\beta d_k}\longrightarrow g_1.
$$

对 $\ell=1,2$，定义关于最低能量的幂平均 $M_\ell(\beta)=\sum_{i\in I}p_i(\beta)(E_i-e_1)^\ell$。用命题 1.7 的分组概率计算，最低能级的项为零，故

$$
\begin{aligned}
M_\ell(\beta)
&=\frac{\sum_{k=2}^m g_k d_k^\ell e^{-\beta d_k}}{D(\beta)},\\
e^{\beta\delta}M_\ell(\beta)
&=\frac{g_2\delta^\ell+\sum_{k=3}^m g_k d_k^\ell e^{-\beta(d_k-\delta)}}{D(\beta)}
\longrightarrow \frac{g_2}{g_1}\delta^\ell.
\end{aligned}
$$

这里 $k\ge 3$ 的各项因 $d_k-\delta>0$ 而趋于零；若 $m=2$，这一段求和为空。因为 $M_1=U-e_1$，第一个所求极限是 $\delta g_2/g_1$。

把定义 1.2 中的偏差写成 $E_i-U=(E_i-e_1)-M_1$ 再展开平方，得 $V=M_2-M_1^2$。由命题 1.7，$M_1\to 0$，而上式已经表明 $e^{\beta\delta}M_1$ 有有限极限。因此

$$
e^{\beta\delta}M_1^2=(e^{\beta\delta}M_1)M_1\longrightarrow 0.
$$

所以第二个所求极限是 $\delta^2 g_2/g_1$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 按定义 2.1，只在正概率的位置求和：
$$
H(p)=-2\cdot\frac12\log\frac12=\log 2,\qquad
H(q)=-2\cdot\frac14\log\frac14-\frac12\log\frac12=\frac32\log 2.
$$
在 $\operatorname{supp}p=\{a,b\}$ 上，$q$ 处处为正，故由定义 2.3，
$$
D(p\|q)=2\cdot\frac12\log\frac{1/2}{1/4}=\log 2.
$$
反过来，$q(c)=1/2>0$ 而 $p(c)=0$，所以按同一定义，$D(q\|p)=+\infty$。

命题 2.4 的证明给出的下界是 $1-(1/4+1/4)=1/2$，恰好等于 $q$ 在 $c$ 上的质量。这个下界没有取等：在 $a,b$ 上都有 $q(x)/p(x)=1/2\ne1$，所以证明中的对数不等式严格成立，得到 $\log 2>1/2$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 由于 $e^{-\beta\Delta}=1/2$，三个状态的权重依次为 $1,1/2,1/2$。因此
$$
Z_\beta=2,\qquad g_\beta=(1/2,1/4,1/4).
$$
状态集有限非空，能量为实数，且 $\beta>0$，故定理 2.5 适用，最小自由能为 $-\log 2/\beta$。按定义 2.3，
$$
D(p\|g_\beta)=\frac12\log\frac{1/2}{1/2}
             +\frac12\log\frac{1/2}{1/4}
             =\frac12\log 2.
$$
由定理 2.5 的差额公式，$p$ 的自由能比最小值高 $\log 2/(2\beta)$。

两张表都把一半概率放在能量为 $\Delta$ 的状态上，所以平均能量都是 $\Delta/2$。由定义 2.1，$H(p)=\log 2$，而
$$
H(g_\beta)=-\frac12\log\frac12-2\cdot\frac14\log\frac14
=\frac32\log 2.
$$
两者的能量项相同，自由能差完全来自熵差。Gibbs 分布把高能级上的概率均分给两个状态，在不增加平均能量的情况下提高了熵。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 每个受限分布限制到 $A$ 上仍是概率分布；反过来，$A$ 上的分布在 $S\setminus A$ 上补零，就得到一个受限分布。由定义 2.1 和定义 2.2，这一对应不改变平均能量、熵或自由能，因为 $A$ 外的概率为零。

令 $Z_{\beta,A}=\sum_{x\in A}e^{-\beta E(x)}$。集合 $A$ 有限非空，限制到 $A$ 上的能量仍为实值，且 $\beta>0$。把定理 2.5 用在 $A$ 上，得到唯一的受限最小点
$$
p_A^*(x)=
\begin{cases}
e^{-\beta E(x)}/Z_{\beta,A}, & x\in A,\\
0, & x\notin A.
\end{cases}
$$
受限最小值为 $-\log Z_{\beta,A}/\beta$。定理 2.5 用在 $S$ 上时，不受限最小值为 $-\log Z_\beta/\beta$。又因为 $\sum_{x\in A}g_\beta(x)=Z_{\beta,A}/Z_\beta$，所以受限最小值减去不受限最小值为
$$
\frac{1}{\beta}\log\frac{Z_\beta}{Z_{\beta,A}}
=-\frac1\beta\log\left(\sum_{x\in A}g_\beta(x)\right).
$$
若 $A=S$，括号内的概率和为 $1$，差为零。若 $A$ 是真子集，因为 $g_\beta$ 在每个状态上都为正，括号内的概率和严格介于 $0$ 与 $1$ 之间，差严格为正。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。**

（1）在题设的有限非空状态集、实值能量和正参数条件下，定理 2.5 适用。将其恒等式与定义 2.2 合用，对任意满足 $E_p=m$ 的分布得到
$$
D(p\|g_\beta)=\beta m+\log Z_\beta-H(p).
$$
由命题 2.4，$H(p)\le\beta m+\log Z_\beta$，且等号当且仅当 $p=g_\beta$。按 $m$ 的定义，$g_\beta$ 本身满足约束，所以它是唯一的熵最大点，最大熵为 $\beta m+\log Z_\beta$。

（2）记 $e_*=\min_{x\in S}E(x)$，$A=\{x\in S:E(x)=e_*\}$。由于 $S$ 有限非空，$A$ 非空。对任意 $p\in\mathcal P(S)$，由定义 2.1，
$$
E_p-e_*=\sum_{x\in S}p(x)\bigl(E(x)-e_*\bigr).
$$
右边每项都非负，且 $A$ 外每个状态的能量差严格为正。因此和为零当且仅当 $A$ 外的概率全部为零。约束下的分布于是恰好是 $A$ 上的分布在 $A$ 外补零，补零不改变熵。将命题 2.7 的熵上界用于非空有限集 $A$，得到最大熵 $\log |A|$，且只有在 $A$ 上均匀分布、在 $A$ 外取零时才能达到它。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 对每个 $\beta>0$，定理 2.5 给出 $\min_{p\in\mathcal P(S)}F_\beta(p)=-\log Z_\beta/\beta$。按命题 2.7，$Z_0=n$。因此所求极限的括号内是
$$
-\frac{\log Z_\beta-\log Z_0}{\beta}.
$$
指数权重公式对所有实数 $\beta$ 都有意义。由于 $S$ 有限非空，$Z_\beta$ 是有限个正的可微函数之和，始终为正，故 $\log Z_\beta$ 在零点可微。逐项求导，再用链式法则，得到
$$
\left.\frac{d}{d\beta}\log Z_\beta\right|_{\beta=0}
=\frac{\sum_{x\in S}(-E(x))e^{-0E(x)}}{Z_0}
=-\frac{1}{n}\sum_{x\in S}E(x).
$$
括号内是 $\log Z_\beta$ 在零点的差商取负号，所以它的右极限就是题中的均匀平均能量。

若只有一个状态 $x$，则 $\log n=0$，而唯一的概率分布熵为零，平均能量为 $E(x)$。因此括号内对每个 $\beta>0$ 都等于 $E(x)$，不必取极限。

</div>
