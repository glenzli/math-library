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

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 由商法则与命题 1.3，
$$
p_{\beta,E}'(s)=\left(-E(s)-\frac{Z_E'}{Z_E}\right)p_{\beta,E}(s)
=(U_E-E(s))p_{\beta,E}(s).
$$
对方差的有限和求导。平方项的导数贡献为 $-2U_E'\sum_s(E(s)-U_E)p_{\beta,E}(s)=0$，因为该和是中心化后的均值。其余项代入上式，就得到所求的负三阶中心矩。指定的三个状态在 $\beta=0$ 等概率，能量的均值为 $4\varepsilon/3$，偏差为 $-4\varepsilon/3,-\varepsilon/3,5\varepsilon/3$。代入得到 $V_E'(0)=-20\varepsilon^3/27$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 对每个 $s\in S$，相同的概率给出 $e^{-\beta_0 H(s)}/Z_H=e^{-\beta_0 E(s)}/Z_E$，其中两个配分函数都在 $\beta_0$ 处取值。取自然对数得
$$
H(s)-E(s)=\frac{\log Z_E(\beta_0)-\log Z_H(\beta_0)}{\beta_0}.
$$
右端与状态无关。反过来，若 $H-E$ 是常数，命题 3.2 的概率不变结论适用。当 $\beta_0=0$，所有状态都等概率；例如取两张能量表 $(0,1)$、$(0,2)$，概率相同，但差 $(0,1)$ 不是常数。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 对每个固定 $x>0$，$q(x)=r/(r+e^x)$ 随 $r$ 严格增大，所以 $H_{r_2}(x)>H_{r_1}(x)$。在 $H_{r_1}$ 的零点处，$H_{r_2}$ 仍为正。由定理 3.5 的严格递减性，新的零点必须更大。固定 $\Delta$ 时 $T_*=\Delta/(k_{\mathrm B}x_*)$，因此峰温降低。在峰值方程中解出 $q(x_*)=\tfrac12-1/x_*$，代入热容公式得到
$$
\frac{C_E(T_*)}{k_{\mathrm B}}=x_*^2q(x_*)(1-q(x_*))=\frac{x_*^2}{4}-1.
$$
这随正的 $x_*$ 严格增大，所以峰高度升高。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 指数权重变为 $e^{-\beta a}e^{-(c\beta)E(s)}$，公共因子约掉，故 $p_{\beta,\widehat E}=p_{c\beta,E}$。在这个分布下，均值与方差分别为
$$
U_{\widehat E}(\beta)=a+cU_E(c\beta),\qquad
V_{\widehat E}(\beta)=c^2V_E(c\beta).
$$
代入命题 3.4 得
$$
C_{\widehat E}(T)=k_{\mathrm B}\beta^2c^2V_E(c\beta)
=k_{\mathrm B}(c\beta)^2V_E(c\beta)=C_E(T/c),
$$
最后一步用到 $c/(k_{\mathrm B}T)=1/(k_{\mathrm B}(T/c))$。乘法尺度改变峰所在的温度，不改变峰的高度。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 命题 3.4 给出 $T^2 C_E(T)=V_E(\beta)/k_{\mathrm B}$，且 $\varepsilon/(k_{\mathrm B}T)=\beta\varepsilon$。最低能级有一个状态，第一激发能级有两个状态，能隙为 $\varepsilon$。因此练习 1.5 给出第一个极限 $2\varepsilon^2/k_{\mathrm B}$；其中的因子 $2$ 是第一激发能级与最低能级的简并度之比。

高温极限下四个状态等概率，均值为 $\varepsilon/4$，二阶矩为 $5\varepsilon^2/4$。方差为 $5\varepsilon^2/4-(\varepsilon/4)^2=19\varepsilon^2/16$，故第二个极限是 $19\varepsilon^2/(16k_{\mathrm B})$。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解**

因为 $\Delta>0$ 且 $a=0$，事件 $H_5=k\Delta$ 等于事件 $K_5=k$。由命题 4.2，$p=1/(1+2)=1/3$。记 $b_k=P_5(K_5=k)$。用命题 4.3 的二项公式，对 $0\le k\le 4$ 有
$$
\frac{b_{k+1}}{b_k}
=\frac{5-k}{k+1}\frac{p}{1-p}
=\frac{5-k}{2(k+1)}.
$$
这个比值在 $k=0$ 时大于 $1$，在 $k=1$ 时等于 $1$，在 $k\ge 2$ 时小于 $1$。所以概率最大的能量有两档，对应 $k=1$ 和 $k=2$。

单个含 $k$ 个状态 $1$ 的构型，其未归一化权重是 $e^{-\beta k\Delta}=2^{-k}$，随 $k$ 严格递减。因此唯一概率最大的单个构型是五个坐标全为 $0$ 的构型。比较能量档时，要把该档的 $\binom{5}{k}$ 个构型的概率相加；比较单个构型时没有这个倍数。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解**

由于 $-\beta H_N(x)+sK_N(x)=-\beta Na+\sum_i(s-\beta\Delta)x_i$，逐坐标求和给出
$$
Z_N(\beta,s)=e^{-\beta Na}(1+e^{s-\beta\Delta})^N,\qquad
p_s=\frac{e^{s-\beta\Delta}}{1+e^{s-\beta\Delta}}.
$$
与命题 4.2 一样，归一化权重是单坐标权重的乘积，故各坐标相互独立，取 $1$ 的概率是 $p_s$。

可对有限和逐项求导，而 $Z_N>0$。先对 $s$ 求导，得到 $\partial_s\log Z_N=\mathbb E_{\beta,s}K_N$。再用商法则对 $\beta$ 求导：
$$
-\partial_\beta\mathbb E_{\beta,s}K_N
=\mathbb E_{\beta,s}(H_N K_N)-
   (\mathbb E_{\beta,s}H_N)(\mathbb E_{\beta,s}K_N).
$$
这正是所求协方差。由 $H_N=Na+\Delta K_N$，协方差等于 $\Delta\operatorname{Var}_{\beta,s}(K_N)=N\Delta p_s(1-p_s)$；这也可从 $\partial_s\log Z_N=Np_s$ 与 $\partial_\beta p_s=-\Delta p_s(1-p_s)$ 直接验算。由于 $0<p_s<1$，它只在 $\Delta=0$ 时为零。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解**

此时 $\beta\Delta=\log 2$，所以 $p=1/3$。命题 4.3 中的 $u=3(1/3)=1$，$v=9(1/3)(2/3)=2$。由命题 4.4，
$$
P_N(|U_N-1|\ge 1/5)\le \frac{2}{N(1/5)^2}=\frac{50}{N}.
$$
因此 $N\ge 1000$ 是充分条件。这不声称 $1000$ 是真实概率达到要求的最小自旋数。

改取 $a=-1$ 后，每个构型的总能量都减去 $N$。所有未归一化权重同时乘以 $e^{\beta N}$，所以 Gibbs 概率不变。新的每自旋能量是 $U_N-1$，新均值是 $0$，中心化偏差与原来逐构型相等，故所问概率完全不变。总能量的标准差仍为 $\sqrt{2N}$，但总均值为零，以总均值的绝对值作分母的比值不再有定义。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解**

对 $j\in\{A,B\}$，记
$$
z_j=1+e^{-\beta\Delta_j},\qquad
p_j=\frac{1}{1+e^{\beta\Delta_j}},\qquad
u_j=\Delta_jp_j,\qquad
v_j=\Delta_j^2p_j(1-p_j).
$$
记两盒总能量分别为 $H_A,H_B$。拼合后的每个构型可唯一写成一对 $(x,y)$，能量是 $H_A(x)+H_B(y)$。因此对 $x,y$ 分别求和，得到
$$
Z_{m,n}=\left(\sum_x e^{-\beta H_A(x)}\right)
         \left(\sum_y e^{-\beta H_B(y)}\right)=z_A^m z_B^n,
$$
最后一步在两盒内分别使用了命题 4.2。由于 Gibbs 权重与归一化因子都按盒分解，两盒的构型独立。拼合系统有限非空，能量实值且 $\beta>0$，故按第二章的有限态自由能公式，其每自旋自由能为
$$
\frac{F_{m,n}}{L}
=-\frac{m\log z_A+n\log z_B}{\beta L}.
$$

令 $U=(H_A+H_B)/L$。由命题 4.3 分别求出两盒的均值与方差；因两盒独立，中心化能量的乘积期望为零，故
$$
\mathbb E U=\frac{mu_A+nu_B}{L},\qquad
\operatorname{Var}(U)=\frac{mv_A+nv_B}{L^2}
\le \frac{\max(v_A,v_B)}{L}.
$$
沿题设序列，$\mathbb E U$ 趋于 $u_*=\lambda u_A+(1-\lambda)u_B$。对任意固定的 $\varepsilon>0$，在序列的充分后面有 $|\mathbb E U-u_*|<\varepsilon/2$。由三角不等式，$|U-u_*|\ge\varepsilon$ 会推出 $|U-\mathbb E U|\ge\varepsilon/2$。命题 4.4 证明中的指示函数不等式也适用于这里的有限概率空间，所以
$$
P_{m,n}(|U-u_*|\ge\varepsilon)
\le \frac{4\operatorname{Var}(U)}{\varepsilon^2}
\le \frac{4\max(v_A,v_B)}{L\varepsilon^2}\longrightarrow 0.
$$
这就是所求集中结论。即使 $\lambda$ 为 $0$ 或 $1$，证明也不变，占比趋零的盒子不贡献集中位置。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解**

令 $p=(1+e^{\beta\Delta})^{-1}$、$s(p)=-p\log p-(1-p)\log(1-p)$。由命题 4.2，$P_N(x)=\prod_i q(x_i)$，其中 $q(1)=p$、$q(0)=1-p$。因此
$$
S(P_N)=\mathbb E_{P_N}[-\log P_N(X)]
=\sum_{i=1}^N\mathbb E_{P_N}[-\log q(X_i)]=Ns(p),
$$
这里 $X=(X_1,\ldots,X_N)$ 是随机构型。反例 4.6 的 $Q_N$ 只给全 $0$ 和全 $1$ 两个构型正概率，分别为 $1-p,p$，所以 $S(Q_N)=s(p)$。

两个分布下的每个坐标都有均值 $p$。由定义 4.1 的能量公式，两者的平均能量都是 $N(a+\Delta p)$。第二章的有限态变分原理适用于本题的有限非空构型空间、实值能量、计数权重和 $\beta>0$：在该空间上的所有概率分布 $R$ 中，$\mathcal F_\beta(R)$ 的最小值为 $F_N=-\beta^{-1}\log Z_N$，由 Gibbs 分布 $P_N$ 取到。于是
$$
\mathcal F_\beta(Q_N)-F_N
=\mathcal F_\beta(Q_N)-\mathcal F_\beta(P_N)
=\frac{(N-1)s(p)}{\beta}>0.
$$
严格不等号来自 $N\ge 2$、$\beta>0$ 和 $0<p<1$。全同分布没有改变平均能量，但知道一个坐标便知道整盒构型，联合熵比乘积分布小。正是这个熵差使它的试探自由能高于最小值。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1　题解。** 由命题 5.2，同向与反向各有两个状态，且有限参数下四个状态的概率都为正。因此必须有 $0<q<1$，并且
$$
\frac{q}{1-q}=\frac{2e^{\beta J}}{2e^{-\beta J}}=e^{2\beta J}.
$$
反过来，对每个 $q\in(0,1)$，取
$$
J=\frac{1}{2\beta}\log\frac{q}{1-q}
$$
就满足这个概率比，因而同向概率恰为 $q$。因为 $\beta>0$ 且指数函数严格递增，这个 $J$ 唯一。端点 $q=0,1$ 都没有有限的解。

在温度 $T_0$ 下，概率比为 $(9/10)/(1/10)=9$。温度加倍时，逆温减半，所以保持 $J$ 不变会使 $e^{2\beta J}$ 变为原值的平方根 $3$。新概率 $q'$ 满足 $q'/(1-q')=3$，故 $q'=3/4$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2　题解。** 令 $c=\tanh(\beta J)$。由命题 5.4，$c$ 是同向概率减去反向概率，故同向总概率为 $(1+c)/2$。命题 5.2 表明两个同向状态等概率。它们分别给出 $M=2$ 和 $M=-2$，而两个反向状态都给出 $M=0$。所以
$$
\mathbb P(M=2)=\mathbb P(M=-2)=\frac{1+c}{4},
\qquad
\mathbb P(M=0)=\frac{1-c}{2}.
$$
其余取值的概率为零。正负两项抵消，故 $\mathbb EM=0$，从而
$$
\operatorname{Var}(M)=\mathbb E[M^2]
=4\left(\frac{1+c}{4}+\frac{1+c}{4}\right)=2(1+c).
$$

在同向状态中 $H=-J$，在反向状态中 $M=0$，所以在每个状态上都有 $MH=-JM$。于是 $\mathbb E[MH]=-J\mathbb E[M]=0$。由定义 5.3，$\operatorname{Cov}(M,H)=0$。

若 $J=0$，则 $H$ 恒为零，所以与 $M$ 独立。若 $J\ne0$，则 $M=0$ 时必有 $H=J\ne-J$，故
$$
\mathbb P(M=0,H=-J)=0.
$$
但 $\mathbb P(M=0)$ 与 $\mathbb P(H=-J)$ 都为正，因为命题 5.2 中反向和同向状态都有正概率。因此这个联合概率不等于相应边际概率的乘积，二者不独立。独立的充要条件是 $J=0$。

命题 5.5 讨论的是原来的两自旋，不是 $M$ 与 $H$。在这道题里，$H$ 能区分 $M=0$ 和 $|M|=2$，却不能区分 $M=2$ 和 $M=-2$。后两个取值的贡献恰好在协方差计算中抵消。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3　题解。** 令 $c=\tanh(\beta J)$。由命题 5.4 的边际概率与命题 5.5 的条件概率，原来的联合概率为
$$
p(a,b)=\mathbb P(\sigma_1=a,\sigma_2=b)=\frac{1+ab\,c}{4}.
$$
读到 $R=a$ 有两种互斥的来源：$N=+1$ 且 $\sigma_1=a$，或 $N=-1$ 且 $\sigma_1=-a$。利用 $N$ 与整对自旋的独立性，
$$
\begin{aligned}
\mathbb P(R=a,\sigma_2=b)
&=(1-\varepsilon)p(a,b)+\varepsilon p(-a,b)\\
&=\frac{1+ab(1-2\varepsilon)c}{4}.
\end{aligned}
$$
对 $b=+1,-1$ 求和得到 $\mathbb P(R=a)=1/2$。因此
$$
\mathbb P(\sigma_2=b\mid R=a)=\frac{1+ab(1-2\varepsilon)c}{2}.
$$
右自旋的边际仍为 $1/2$。上述条件概率对每个 $a,b$ 都等于边际概率，当且仅当 $(1-2\varepsilon)c=0$。所以独立性恰好出现在 $\varepsilon=1/2$ 或 $\beta J=0$ 时。

$R$ 和 $\sigma_2$ 的均值都为零。用联合概率式将 $ab=+1$ 的两项相加，再减去 $ab=-1$ 的两项，由定义 5.3 得
$$
\operatorname{Cov}(R,\sigma_2)=\mathbb E[R\sigma_2]=(1-2\varepsilon)c.
$$
若 $c\ne0$，新协方差恰在 $\varepsilon>1/2$ 时与原来反号；$\varepsilon=1/2$ 时变为零，而不是反号。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4　题解。** 由命题 5.4，$c(\beta,J)=\tanh(\beta J)$。固定 $J>0$ 后令 $\beta\to+\infty$，由命题 5.7，协方差趋于 $1$，所以再令 $J\downarrow0$ 仍得到 $1$。若反过来，固定有限的 $\beta>0$ 后令 $J\downarrow0$，则 $\beta J\to0$，由连续性可知协方差趋于 $0$。再令 $\beta\to+\infty$ 得到的仍是 $0$。因此
$$
\lim_{J\downarrow0}\lim_{\beta\to+\infty}c(\beta,J)=1,
\qquad
\lim_{\beta\to+\infty}\lim_{J\downarrow0}c(\beta,J)=0.
$$

沿题给的调节方式，有 $\beta J=(\beta J_0)s^{-p}=s^{1-p}$。当 $0<p<1$ 时，$s^{1-p}\to+\infty$，协方差趋于 $1$；当 $p=1$ 时，$s^{1-p}=1$，协方差恒为 $\tanh 1$；当 $p>1$ 时，$s^{1-p}\to0$，协方差趋于 $0$。这里用到了 $\tanh$ 在零点的连续性，以及由 $\tanh x=(1-e^{-2x})/(1+e^{-2x})$ 得到的正无穷处极限 $1$。

这三种情形都满足 $T\downarrow0$ 和 $J\downarrow0$，却给出不同的极限。因此仅知道温度与耦合都趋于零还不够；必须比较它们，使乘积 $\beta J$ 的极限行为得到确定。命题 5.7 的低温结论固定了 $J$，并没有让它随温度减小。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1　题解。** 仍用命题 6.2 的双射 $\sigma\leftrightarrow(\sigma_1,R_1,\ldots,R_{n-1})$。在新坐标下，权重为 $\prod_{k=1}^{n-1}e^{K_kR_k}$，对首格和各键分别求和便得到
$$
Z_n=2\prod_{k=1}^{n-1}2\cosh K_k.
$$
各键独立且 $\mathbb E R_k=\tanh K_k$。当 $i\le j$ 时，由 $\sigma_i\sigma_j=\prod_{k=i}^{j-1}R_k$，有 $\mathbb E(\sigma_i\sigma_j)=\prod_{k=i}^{j-1}\tanh K_k$。当 $i>j$ 时互换 $i,j$；同点时空乘积为 $1$。四格例中的首末相关为 $(1/2)(-1/2)(1/4)=-1/16$，故同向概率是 $(1-1/16)/2=15/32$。每条键为畴壁的概率是 $(1-\tanh K_k)/2$，相加得到均值 $1/4+3/4+3/8=11/8$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2　题解。** 令 $p=(1-c)/2$。给定 $\sigma_1=a$ 不改变任何键的概率，所以这一步之后 $D_n$ 仍是命题 6.2 的二项变量。再要求 $\sigma_n=b$ 等价于 $\prod_{i=1}^{n-1}R_i=ab$，即 $(-1)^{D_n}=ab$。由命题 6.3，在前一条件下该事件概率为 $(1+ab c^{n-1})/2>0$。因此对 $0\le k\le n-1$，
$$
P_n(D_n=k\mid\sigma_1=a,\sigma_n=b)
=\frac{\binom{n-1}{k}p^k(1-p)^{n-1-k}\,1_{\{(-1)^k=ab\}}}{(1+ab c^{n-1})/2},
$$
其余 $k$ 概率为零。$n=4$、$p=1/4$ 且 $ab=-1$ 时，允许的两项二项权重为 $3(1/4)(3/4)^2=27/64$ 与 $(1/4)^3=1/64$。用两项之和归一化，得到 $27/28$ 与 $1/28$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3　题解。** 命题 6.6 中，$i=3,n=5$ 时 $c^{i-1}=c^{n-i}=1/4$、$c^{n-1}=1/16$。两端都向上时，第三格的条件均值是 $(1/2)/(17/16)=8/17$，向上的概率 $(1+8/17)/2=25/34$。$a=1,b=-1$ 时，分子为零，因而向上的概率为 $1/2$。一般地，当 $i-1=n-i$ 且 $b=-a$ 时，这两个同幂次的项一次乘 $a$、一次乘 $-a$，仍恰好相消。分母由于 $|c|<1$ 严格为正，所以对包括 $c<0$ 在内的所有有限参数，结论不变。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4　题解。** 记 $T_n=\sum_{i=1}^n\sigma_i$，$Z_n(h)=\sum_\sigma w_n(\sigma)e^{hT_n(\sigma)}$。对有限和求导，
$$
\frac{Z_n'(h)}{Z_n(h)}=\mathbb E_{n,h}T_n,\qquad
\frac{Z_n''(h)}{Z_n(h)}=\mathbb E_{n,h}T_n^2.
$$
再由商法则，
$$
\frac{d}{dh}\mathbb E_{n,h}\bar\sigma_n
=\frac1n\left(\frac{Z_n''(h)}{Z_n(h)}-\left[\frac{Z_n'(h)}{Z_n(h)}\right]^2\right)
=n\operatorname{Var}_{n,h}(\bar\sigma_n).
$$
令 $h=0$，命题 6.4 给出 $n\to\infty$ 的极限 $e^{2K}$。在 $c=1/2,n=4$ 时，例题 6.5 给出零场方差 $33/64$，故导数等于 $33/16$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5　题解。** 记 $\lambda=e^{-\alpha}>0$。单键畴壁概率为
$$
p_n=\frac1{1+e^{2K_n}}=\frac1{1+n e^\alpha}.
$$
所以 $(n-1)p_n\to\lambda$、$(n-1)p_n^2\to0$，而 $c_n=\tanh K_n=1-2p_n$。对充分大的 $n$，$c_n>0$；由 $\log(1-x)=-x+O(x^2)$（$x\to0$），
$$
(n-1)\log c_n\longrightarrow-2\lambda.
$$
命题 6.3 的相关是 $c_n^{n-1}$，故极限为 $e^{-2\lambda}$。给定固定的 $k\ge0$，当 $n>k$ 时由命题 6.2，
$$
P_n(D_n=k)=\frac{\prod_{j=1}^{k}(n-j)p_n}{k!}(1-p_n)^{n-1-k}
\ \longrightarrow\ \frac{\lambda^k}{k!}e^{-\lambda}.
$$
第一因子各项 $(n-j)p_n$ 趋于 $\lambda$（$k=0$ 时空乘积为 $1$）；最后一个因子用同一对数估计。这个极限是参数 $\lambda$ 的 Poisson 概率。固定有限 $K$ 时畴壁概率是严格正的常数，$|c|^{n-1}\to0$。现在每条键出现畴壁的概率按 $1/n$ 下降，整条链只积累了有限的平均畴壁数，两端相关不会像固定温度那样消失。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1　题解。** 在任一方向 $e_j$ 上，只有坐标 $m,2m,\ldots,(q-1)m$ 到下一层的键被划开，共 $q-1$ 个切面。指定一条跨面键的起点时，其余 $d-1$ 个坐标各有 $n$ 种选法，故该方向的删键数为 $(q-1)n^{d-1}$。每条键只按正方向记一次，不能把到下一层、从下一层返回算成两条不同键。由命题 7.2，
$$
\left|\log Z_n(h)-q^d\log Z_m(h)\right|\le S(q-1)n^{d-1}.
$$
除以 $n^d$，并用 $n=qm$，得到所需界。估计对各方向都取了 $|K_j|$，不要求符号一致。$q=1$ 时没有切面，误差为零。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2　题解。** 固定 $m$，取 $n_j\ge m$，令 $q_j=\lfloor n_j/m\rfloor$、$N_j=q_jm$、$V=\prod_j n_j$、$V_0=\prod_j N_j$。先用边长 $m$ 的方箱填满内盒 $\prod_j\{1,\ldots,N_j\}$，其余 $V-V_0$ 格视作单格。核心区域沿第 $j$ 个方向删掉 $(q_j-1)\prod_{k\ne j}N_k$ 条键，至多是 $V/m$。接触余格的其余被删键的加权误差至多 $2S(V-V_0)$。和定理 7.3 同样应用命题 7.2、以及 $|p_1(h)-p_m(h)|\le2B$，得
$$
|p_\Lambda(h)-p_m(h)|\le S/m+(2S+2B)(1-V_0/V).
$$
由于 $1-\prod_j (N_j/n_j)\le\sum_j(1-N_j/n_j)\le\sum_j m/n_j$，只要最小边长趋于无穷，对固定 $m$ 就有 $V_0/V\to1$。定理 7.3 还给出 $|p_m(h)-p(h)|\le S/m$；合并后令 $m\to\infty$ 即证自由边界的极限。

固定外部朝向多出第 $j$ 个方向的 $2V/n_j$ 条边界键，所以压力误差至多 $2\sum_j |K_j|/n_j$，也趋于零。这两处都没有使用边长比有界。若某个方向不变大，余条带不一定可忽略，边界键的每格权重也不一定趋零。例如取 $d=2$、$n_1=1$、$n_2\to\infty$、$K_1\ne0$、$K_2=0$、$h=0$，盒内没有带非零耦合的键，故每格压力恒为 $\log2$；而方箱压力极限是例题 7.4 的 $\log(2\cosh K_1)>\log2$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3　题解。** 加入环绕键就是对开链中的每个构型乘 $e^{K\sigma_n\sigma_1}$，所以配分函数之比为开链期望
$$
\mathbb E_n e^{K\sigma_n\sigma_1}
=\cosh K+\sinh K\,\mathbb E_n(\sigma_n\sigma_1).
$$
命题 6.3 给出 $\mathbb E_n(\sigma_n\sigma_1)=c^{n-1}$，故比值等于 $\cosh K(1+c^n)$。因 $|c|<1$，$n(p_n^{\mathrm{per}}(0)-p_n(0))=\log\cosh K+\log(1+c^n)\to\log\cosh K$。此外每个构型的乘数介于 $e^{-|K|}$ 与 $e^{|K|}$ 之间；其期望也在同一区间，取对数再除以 $n$ 就得到有限箱误差界。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4　题解。** 配分函数是 $2\cosh(Vh+\delta_V)$。由 $e^{|x|}\le2\cosh x\le 2e^{|x|}$，
$$
|h+\delta_V/V|\le V^{-1}\log Z_V(h)\le |h+\delta_V/V|+(\log2)/V.
$$
代入假设，两边都趋于 $|h|$。在 $h=0$，磁化的可能值是 $+1,-1$，概率之差为 $\tanh\delta_V$，这就是均值。
（a）常数取 $\delta_V=\tfrac12\log((1+u)/(1-u))$，则均值恒为 $u$。
（b）取 $\delta_V=\sqrt V$，则均值趋于 $1$。
（c）取 $\delta_V=(-1)^V\sqrt V$，则均值的偶、奇子序列分别趋于 $1,-1$。这三种做法都满足 $\delta_V/V\to0$，所以同一个极限压力尖点并没有选择出唯一有限体积磁化。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5　题解。** 所有方向的耦合都为零时，任一边界的配分函数都为 $(2\cosh h)^{n^d}$。于是有限箱压力和极限压力等于 $p(h)=\log(2\cosh h)$。按定理 7.6 的有限和求导公式，
$$
\mathbb E_{n,h}M_n=\tanh h,\qquad
\operatorname{Var}_{n,h}(M_n)=\frac{1-\tanh^2 h}{n^d}.
$$
对任意实数 $t$，因 $p''(x)=1-\tanh^2 x\le1$，Taylor 公式给出 $p(h+t)-p(h)-t\tanh h\le t^2/2$。写 $V=n^d$，用同一定理证明中的矩生成函数公式，得到 $\mathbb E e^{t V(M_n-\tanh h)}\le e^{Vt^2/2}$。对上尾使用 $t=\varepsilon>0$，指数变量在事件上至少为 $e^{V\varepsilon^2}$；由 Markov 不等式，上尾至多 $e^{-V\varepsilon^2/2}$。对下尾取 $t=-\varepsilon$，阈值和上界相同。两项相加即可。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 将所有包含 $x$ 的键与场项集中起来，给定邻居后对数权重就是 $\sigma_x H_x$ 加上与 $\sigma_x$ 无关的常数，其中
$H_x=h+\sum_jK_j(\eta_{x-e_j}+\eta_{x+e_j})$。故正自旋的概率是
$e^{H_x}/(e^{H_x}+e^{-H_x})=(1+\tanh H_x)/2$，取 $+1,-1$ 的加权平均便得到 $\tanh H_x$。一维无场下，两邻居都为正时 $H_x=2K$，均值是 $\tanh(2K)$；一正一负时 $H_x=0$，均值为零。只有含 $x$ 的键留在条件式中，不需要对整个盒子的配分函数求导。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 式（8.6）应用于单点 $i$，对 $x=\pm1$ 代入式（8.4）得
$$
\mathbb P(\sigma_i=x\mid s_-,s_+)
 =\frac{(1+\kappa^i s_- x)(1+\kappa^{n+1-i}s_+x)}
        {2(1+\kappa^{n+1}s_-s_+)} .
$$
乘 $x$ 后对两种取值求和，常数项和 $x^2$ 项都因奇性抵消，留下
$$
\mathbb E[\sigma_i\mid s_-,s_+]
 =\frac{\kappa^i s_-+\kappa^{n+1-i}s_+}{1+\kappa^{n+1}s_-s_+}.
$$
$n=i=1$、两端为正得到 $2\kappa/(1+\kappa^2)=\tanh(2K)$；两端一正一负则分子为零。有限 $K$ 保证分母在任一边界下都非零。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 单点均匀取正负，故 $\mathbb E\sigma_i=0$。若 $j\ge i$，式（8.4）给 $\mathbb E[\sigma_j\mid\sigma_i]=\kappa^{j-i}\sigma_i$（$j=i$ 时也是恒等式）。乘 $\sigma_i$ 后平均，得 $\mathbb E(\sigma_i\sigma_j)=\kappa^{j-i}$，交换顺序得到一般的 $\kappa^{|j-i|}$。若 $K<0$，奇数间距相关为负、偶数间距为正。对每个有限 $K$ 先让间距趋无穷，结果是零，再令 $K\to+\infty$ 仍是零；若先对固定间距令 $K\to+\infty$，相关趋于一，再增大间距仍是一。两种顺序不同，不能由一维有限温度的衰减推出零温极限也按同一速度衰减。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 两端都正时，内部 $(+,+)$ 的三条键都给 $+K$，权重为 $e^{3K}$；$(+,-),(-,+),(-,-)$ 均有两条反向键和一条同向键，权重各为 $e^{-K}$。所以
$$
\mathbb P_{\mathrm{fixed}}(+,+)=\frac{e^{4K}}{e^{4K}+3}.
$$
自由边界只有内侧一条键，两种同向权重 $e^K$、两种反向权重 $e^{-K}$，故 $\mathbb P_{\mathrm{free}}(+,+)=e^{2K}/[2(e^{2K}+1)]$。写 $z=e^{2K}>0$，两式之差为 $z(z-1)(z+3)/[2(z+1)(z^2+3)]$，所以 $K>0$ 时两端的正边界提高了这个概率，$K<0$ 时反而降低；$K=0$ 时两个概率都为 $1/4$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 任给有限坐标集，当 $n$ 足够大，它全落在 $[-n,n]$ 内，故局部边际最终恒为全正。局部极限是全空间都正的构型的点质量。可是在 $[-2n,2n]$ 内，$\mu_n$ 的正自旋有 $2n+1$ 个，负自旋有 $2n$ 个，平均为 $1/(4n+1)\to0$；局部极限在每个这样的窗口的平均都为一。局部收敛只要求每个**事先固定**的区域边际接近；这里窗口随 $n$ 增长，总有很多点位于尚未稳定的区域。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 当 $a=0$ 时，两个有符号总场是 $K_j,-K_j$，比较正自旋概率得到
$|\tanh K_j-\tanh(-K_j)|/2=\tanh|K_j|$，所以统一上界恰好达到。具体可取一维、耦合 $K$，比较左邻从正翻负；把右邻固定为正，取外场 $h=-K$，则来自右邻和外场的总贡献正好为零。在某个固定的模型里，邻居配置及外场未必能凑出零场，此时统一上界仍有效，但它未必达到。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 四个邻居各影响至多 $1/5$，故 $q=4/5$。中心 $x=(0,0)$ 到盒外最近是五步，右邻点 $y=(1,0)$ 到盒外最近是四步。定理 9.2 给单点总变差上界 $(4/5)^5$，两点联合上界
$$
(4/5)^5+(4/5)^4=\frac{2304}{3125}.
$$
这些都是把盒外分歧概率统一压到一以后得到的界，边界完全相反时这一步没有任何变化。因此不必假定两套边界只在少数边界点上相异。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 由推论 9.3，零外场的唯一律在全部自旋同时翻转下不变，所以 $\mathbb E\sigma_x=0$。在 $y=x$ 时协方差就是 $\operatorname{Var}\sigma_x=1$，可视为 $q^0$，约定零步因子一。其他 $y$ 由式（9.5）控制。在最近邻图中，$\operatorname{dist}(x,y)=\|x-y\|_1$，因此
$$
\sum_y|\operatorname{Cov}(\sigma_x,\sigma_y)|
 \le \sum_{z\in\mathbb Z^d}q^{\|z\|_1}
 =\left(1+2\sum_{m\ge1}q^m\right)^d
 =\left(\frac{1+q}{1-q}\right)^d.
$$
第二个等号将非负的和按每一坐标独立分解；当 $q=0$ 时，最后也正确给出一。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 一维点有两个邻居，所以 $q=2(2/3)=4/3>1$，本章逐层乘 $q$ 的上界不再衰减，无法据此判断唯一。另一方面 $K$ 有限，定理 8.4 依然证明无外场的无限链唯一；由练习 8.3，单点平均零、两点协方差恰为 $(2/3)^{|x-y|}$。高温的逐层最坏分歧估计是一个充分条件，不能在失败时取逆命题。这个例子用一维的精确转移核保留了边界平移所具有的结构，因此给得出一般上界漏掉的结论。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 两个水平近邻各贡献至多 $3/10$，两个竖直近邻各贡献至多 $1/10$，所以 $q=2(3/10+1/10)=4/5<1$，按推论 9.3 唯一。若四条边都用最强的 $3/10$，得到 $4(3/10)=6/5>1$，这个统一估计不能给出衰减或唯一性。式（9.2）是逐边翻动后相加，并不要求同一个常数控制所有边；保留方向让真正用到的行和更小。

</div>


## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** 两能级下 $p_\beta(e=1)=e^{-\beta}/(1+e^{-\beta})$，令它等于 $u$，解得 $\beta(u)=\log((1-u)/u)$。对 $s(u)=-u\log u-(1-u)\log(1-u)$ 求导恰得到这一式。$\beta=0$ 时两个状态等概率，因此 $u=1/2$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** 能量约束固定最低状态的份额 $1-u$，两份高能状态份额之和为 $u$。熵的严格凹性迫使两份分得相同，即 $(1-u,u/2,u/2)$。因此
$$
s(u)=-(1-u)\log(1-u)-u\log u+u\log2,\qquad
\beta(u)=\log\frac{2(1-u)}{u}.
$$
第二式也由 $u=2e^{-\beta}/(1+2e^{-\beta})$ 得出。相比无简并时增加了 $u\log2$ 的熵，而在 $\beta=0$ 时平均能量由 $1/2$ 变成 $2/3$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** 每个配置的能量平均是 $k/N$，$k$ 为整数，必为有理数，所以精确取到无理 $u$ 不可能。取 $k$ 为最靠近 $Nu$ 的整数；因 $0<u<1$，有 $0\le k\le N$，且 $|k/N-u|\le1/(2N)<1/N$。因此有 $k$ 个高能状态的类型在这个壳内。定理 10.2 的一般宽度条件是统一方便的充分条件；两能级这个具体取整已在更窄壳里保证非空。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** $\log Z$ 的导数为 $-u(\beta)$，所以上式 (10.5) 对能量求导时，由 $\beta'(u)$ 触发的两项抵消，剩 $s'(u)=\beta(u)$。再求一次导并用反函数公式，得
$$
s''(u)=\beta'(u)=\frac{1}{u'(\beta(u))}
=-\frac{1}{\operatorname{Var}_{p_{\beta(u)}}(e)}<0.
$$
在内部，有限的 $\beta$ 赋给每个状态正权重，能量跨至少两个值，故分母严格正。这与熵作为能量函数在内部严格凹一致。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** 平均能量恰为最小值，迫使高于该值的状态全为零份额。在剩下 $d$ 个状态上，熵最大是均匀分布，值为 $\log d$（例如用相对均匀分布的相对熵非负）。当 $\beta\to+\infty$，将 Gibbs 权重都除以 $e^{-\beta e_{\min}}$ 后，每个最低状态的比权重为 $1$，其余趋零，故极限就是该均匀分布。若所有 $m$ 个状态同能量 $e_0$，则只有 $u=e_0$ 可选，而 $s(e_0)-\beta e_0=\log m-\beta e_0=\log Z(\beta)$，所以 (10.4) 仍成立；只是用能量反求温度不再唯一。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 第一位置为 $1$ 的概率是 $k/N=u$；前一位置取走一个 $1$ 后，第二位置为 $1$ 的概率为 $(k-1)/(N-1)$。故联合概率为 $k(k-1)/(N(N-1))$；这一式在 $k=0$ 时也给零。协方差是该联合概率减 $u^2$，即 $-u(1-u)/(N-1)$。独立正则时，联合概率为 $u^2$ 且协方差为零。微正则的负相关随 $N$ 增长消失，但在有限系统中并不等于正则分布。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** 精确壳中的类型恒为 $(1-u,u)$，因此 (11.1) 中第二项为零。前 $r$ 格得到的无放回标签，和有放回抽出 $r$ 个编号的结果可以比较：只要无重号，二者匹配，所以总变差至多 $r(r-1)/(2N)=o(1)$。在 $r=N$ 时上界远大于 $1$，不提供趋零。例 11.4 还说明在固定内部 $u$ 的这种全局比较下，真实总变差反而趋于 $1$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 由 $w=e^{-\beta}/(1+e^{-\beta})$ 得 $\beta=\log((1-w)/w)$、$\log Z(\beta)=-\log(1-w)$。代入 (11.2) 以及二能级熵的表达式并收集两种状态的项，得到
$$
I_\beta(u)=u\log(u/w)+(1-u)\log((1-u)/(1-w)).
$$
按 $0\log0=0$ 也包含端点。这是 Bernoulli$(u)$ 相对 Bernoulli$(w)$ 的相对熵，非负且恰在 $u=w$ 为零。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 条件律对原律的密度为 $\mathbf1_A/P(A)$，故总变差为
$$
\tfrac12\int |1-\mathbf1_A/P(A)|\,dP
=\tfrac12\bigl((1-P(A))+(1-P(A))\bigr)=1-P(A).
$$
例 11.4 中取 $A=\{E_N=k\}$，正则条件律恰是均匀的精确微正则；因此两全体系综总变差不只是有该下界，而是精确等于 $1-\binom Nk u^k(1-u)^{N-k}$，趋于 $1$。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 允许配置为 $00,01,10$。正则相对权重是 $1,1/2,1/2$，归一后为 $(1/2,1/4,1/4)$；微正则在这个壳均匀，给 $(1/3,1/3,1/3)$。同一精确能量的 $01,10$ 确实权重相同，而把能量为零的 $00$ 也纳入后，正则权重不会自动变相等。

</div>


## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**12.1** 水平的两边各跨 $a$ 条原格键，竖直两边各跨 $b$ 条；对角碰到角点不算近邻。故不一致数为 $2(a+b)$，每条相对于全正的对数权重少 $2K$，总的权重比是 $e^{-4K(a+b)}$。当 $a=b=1$ 时只有中心的四条相邻键不一致，权重比为 $e^{-8K}$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**12.2** 从箱外一个已知为正的点沿任意原格近邻路径到指定格点，每穿过一条被标记的对偶边就变号一次，遇到未标记的键则不变，终点符号因此可重建。标记来自一个实际构型，沿途恢复的正是它的符号，所以用不同路径也不会改变终点。若一个小方格的四个顶点沿周界依次是 $+,-,+,-$，四条键全部不一致，中央对偶点的标记度为四；分解成简单环时可以共享顶点，不能直接把标记图当作顶点两两不交的环。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**12.3** 格点按两个整数格坐标之和的奇偶可分成两类，沿每条边必换类，所以闭环长度为偶数。仍用定理 12.3 的计数上界，将长度写成 $2j$，得到
$$
\frac13\sum_{j\ge2}2j\,q^{2j}
=\frac{2q^4(2-q^2)}{3(1-q^2)^2}.
$$
这是正系数级数，$q\le1/2$ 时最多为代入 $1/2$ 的值 $7/54$。磁化于是至少 $1-2(7/54)=20/27$。计数变严了，但还没有给出实际的临界耦合。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**12.4** “至少一个为负”的概率不超过两个负事件概率之和 $5/24+5/24=5/12$，故都正的概率至少 $7/12$。两自旋不一致蕴含至少一个为负，因此 $\mathbb E(\sigma_x\sigma_y)=1-2\mathbb P(\sigma_x\ne\sigma_y)\ge1-2(5/12)=1/6$。这只是自旋乘积期望的下界，不是减去两单点均值乘积的连通关联下界。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**12.5** 方框轮廓长度为 $32$，两种构型的跨轮廓键都不一致。翻转内部使该处对数键权重增加 $64K$，其他键权重不变。场项的变化是 $-2h\sum_{\mathrm{inside}}\sigma_x$。第一种内部和为 $-64$，总增量 $64K+128h$；第二种内边框有 $64-36=28$ 个负自旋，内核有 $36$ 个正自旋，内部和为 $8$，总增量 $64K-16h$。因此固定长度不足以确定有场时的翻转增益。边界外为正也没有迫使内部都为负。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**13.1** 概率依次为 $p_-=(1+e^2)^{-1},\ p_0=1/2,\ p_+=(1+e^{-2})^{-1}$，严格递增。按邻居总和由小到大排列，$U\le p_-$ 时结果 $(+,+,+)$；$p_-<U\le p_0$ 时为 $(-,+,+)$；$p_0<U\le p_+$ 时为 $(-,-,+)$；若 $U>p_+$ 则为 $(-,-,-)$。因此在每个共同随机数下更新结果都不破坏顺序，而不只是在取边际概率上成立。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**13.2** 记 $P_S$ 为集合 $S$ 内全为正的概率，$P_\varnothing=1$。题设第一项为 $P_{\{x,z\}}-P_{\{x,y,z\}}$。三点都负时，将 $\prod_{\ell\in\{x,y,z\}}(1-\mathbf1_{\sigma_\ell=+1})$ 展开，得
$$
1-P_{\{x\}}-P_{\{y\}}-P_{\{z\}}+P_{\{x,y\}}+P_{\{x,z\}}+P_{\{y,z\}}-P_{\{x,y,z\}}.
$$
每个全正事件递增；它们的概率可以各自单调收敛，即使相减得到的完整着色概率不单调，也仍然收敛。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**13.3** 式（8.2）的两边都对概率测度线性，对 $\mu^\pm$ 成立就对任意 $\mu_\theta$ 成立，故这些混合均为 Gibbs 律。零场下全局反号把 $\mu^+$ 变成 $\mu^-$。固定位置 $x$，令 $m_x=\int\sigma_x\,d\mu^+\ge7/12>0$；则 $\int\sigma_x\,d\mu_\theta=\theta m_x-(1-\theta)m_x=(2\theta-1)m_x$。这是严格递增的，故不同 $\theta$ 得不同的 Gibbs 测度。说正、负两个边界给两种不同的律，不等于 Gibbs 律只有两种。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**13.4** 令 $S_\Lambda=\sum_{x\in\Lambda}\sigma_x$。配分函数比为 $Z^+_{\Lambda,h}/Z^+_{\Lambda,0}=\mathbb E^+_{\Lambda,0}e^{h S_\Lambda}$。经 Jensen、取对数并除以 $|\Lambda|$，压力差至少为 $h\,\mathbb E^+_{\Lambda,0}(S_\Lambda/|\Lambda|)\ge(7/12)h$。正边界多出来 $4n$ 条键，每条对数权重的变化绝对值至多 $K$，故压力差的绝对值不超过 $4K/n$，对 $h=0$ 与给定的正 $h$ 都成立。自由边界压力在两处有极限，正边界收敛到同样的值，原不等式于是可取极限。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**13.5** $K=0$ 时，即使指定外部朝向也没有跨边界的权重，每个格独立，$Z_\Lambda(h)=(2\cosh h)^{|\Lambda|}$，故 $p_\Lambda(h)=\log(2\cosh h)$、单点磁化 $\tanh h$。在 $h=0$ 零磁化，极限压力的导数也是零；这给出平滑零场的具体模型。另一例 $r_n'(0)=0$，但点态极限为 $|h|$，零点左右导数是 $-1,+1$。有限函数可微、其导数在指定点收敛，并不能保证极限函数在该点可微；更不能把零点求导与取极限自动交换。

</div>
