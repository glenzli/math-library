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

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解答。** 全正、全负各只有一项，磁化分别为 $1,-1$，未归一权重均为 $e^\beta/4$；磁化零有两项，总权重 $1/2$。故 $\Pr(M_2=\pm1)=e^\beta/[2(1+e^\beta)]$（两端各自），$\Pr(M_2=0)=1/(1+e^\beta)$。均值为零，方差为 $e^\beta/(1+e^\beta)$；这是光滑函数，在 $\beta=1$ 不跳跃。这里的临界尺度说的是系统大小趋于无穷时的行为。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解答。** $\beta=0$ 时各自旋的权重分开，$Z_n(0,h)=[(e^h+e^{-h})/2]^n=(\cosh h)^n$。函数 $\Phi_{0,h}$ 在内部的导数是 $h-\operatorname{arctanh}m$，严格递减，从正无穷变为负无穷；所以唯一最大点为 $m=\tanh h$。压力是 $\log\cosh h$，场导数也是 $\tanh h$，与磁化的大样本集中点吻合。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解答。** 由 $\operatorname{arctanh}(m_\beta)/m_\beta=\beta$ 及该比值严格递增，$\beta\downarrow1$ 迫使 $m_\beta\to0$。展开得到 $\beta=1+m_\beta^2/3+O(m_\beta^4)$；所以 $(\beta-1)/m_\beta^2\to1/3$，即 $m_\beta^2\sim3(\beta-1)$。正根发出是平方根量级，并非 $\beta-1$ 的线性量级。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解答。** 由命题 14.2，极限律在 $\pm m_\beta$ 各有一半质量。两个测试函数 $m^2,|m|$ 在 $[-1,1]$ 上有界连续，期望极限分别是 $m_\beta^2$ 和 $m_\beta$。有符号的 $m$ 在两分支上互相抵消，所以均值零只说明没有偏向某一支，不表示每份样本的磁化都接近零。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解答。** 写 $F_\varepsilon=\{m\in[-1,1]:\min(|m-m_\beta|,|m+m_\beta|)\ge\varepsilon\}$。它是紧集且避开全部最大点，故 $c=P(\beta,0)-\max_{m\in F_\varepsilon}\Phi_{\beta,0}(m)>0$。定理 14.1 给 $\liminf_n[-n^{-1}\log\Pr(M_n\in F_\varepsilon)]\ge c$。因此例如 $c/2$ 是一个在所有足够大 $n$ 上可用的正衰减指数；这一步不需要两支附近具体的局部波动公式。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解答。** 用偶对称及换元 $y=x^4/12$，$\int_{\mathbb R}e^{-x^4/12}dx=12^{1/4}\Gamma(1/4)/2$，故密度的乘法常数是 $2/[12^{1/4}\Gamma(1/4)]$。第二矩的未归一积分为 $12^{3/4}\Gamma(3/4)/2$，除去归一积分即得 $\sqrt{12}\Gamma(3/4)/\Gamma(1/4)$。由于密度偶对称，这也是方差。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解答。** 取 $m=xn^{-1/4}$，外场送进指数的是 $n h_n m=b\,x n^{-1/4}$，在每个固定 $x$ 处趋零。四次项和温度的二次项却保持为 $-x^4/12+\lambda x^2/2$。同一尾部论证可用 $|b||x|$ 作外场的上界，所以极限与 $b=0$ 相同，仍是对称律。$b>0$ 并不自动使临界放大的分布在极限中偏正；比较场强时必须把它放进整个指数的相应尺度。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解答。** 指数导数为 $\lambda x-x^3/3=x(\lambda-x^2/3)$。当 $\lambda\le0$，指数在正半轴严格递减，偶对称给唯一众数 $0$；当 $\lambda>0$，在正半轴先升后降，于 $x=\sqrt{3\lambda}$ 取极大，另一支为 $-\sqrt{3\lambda}$，零点反而是局部极小。密度在每个有限 $x$ 仍严格为正且连续，两峰不意味着只在两个点有概率质量。上一章低温固定参数下的未放大磁化极限才是两点混合。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解答。** 每个配分函数项对 $h$ 求导添因子 $n M_n$，故 $\partial_h\log Z_n=n\mathbb E M_n$。再求导，分子中新添 $nM_n$，分母导数减去均值的乘积，得 $\partial_h\mathbb E M_n=n(\mathbb E M_n^2-(\mathbb E M_n)^2)$。因此两个场导数分别为所述量。在零场，高温二阶量趋于 $(1-\beta)^{-1}$；恰临界时以 $\sqrt n$ 为量级，除以它趋于 $\sqrt{12}\Gamma(3/4)/\Gamma(1/4)$；低温二阶量除以 $n$ 趋于 $m_\beta^2$。低温量的是对称有限体积的总响应，而非相内响应。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解答。** 此时 $\sqrt n M_n=(\sum_i\sigma_i)/\sqrt n$，各自旋独立且对称，展开四次方只留下四次同一自旋或两个自旋各出现两次。第一类有 $n$ 项，第二类有 $6\binom n2$ 项，每项均值为一。因此四阶矩为 $(n+6\binom n2)/n^2=3-2/n$，趋于 $3$，是标准正态的四阶矩，和 $\beta=0$ 的高温极限吻合。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解答 16.1。** $T$ 的两个特征值为 $5,1$，故 $Z_N=5^N+1$，压力 $\log5$。直接除行和会得转移两行 $(2/3,1/3)$ 与 $(3/7,4/7)$，平稳第一坐标为 $(3/7)/(1/3+3/7)=9/16$，与正确的 $1/4$ 不同。除行和让每条路径乘上依赖中间状态访问次数的因子，这正是差别所在。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解答 16.2。** 记 $A=(P^m)_{a i_0}$、$B=(P^n)_{i_\ell b}$、$C=(P^{m+\ell+n})_{ab}$。路径中间连乘不超过 $1$，所以误差不超过 $|AB/C-\pi_{i_0}|$。分子差可写为 $(A-\pi_{i_0})B+\pi_{i_0}(B-\pi_b)-\pi_{i_0}(C-\pi_b)$，其模至多 $\theta^m+\theta^n+\theta^{m+\ell+n}$。分母 $C\ge\pi_b/2$，所以误差不超过 $2(\theta^m+\theta^n+\theta^{m+\ell+n})/\min_i\pi_i$，对两端一致。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解答 16.3。** 沿边连乘的 $u_{i_{j+1}}/u_{i_j}$ 在闭环上望远镜成为 $1$，每个构型权都不变，配分函数和环律相同。若 $Tr=\lambda r$，则 $\widetilde T$ 的正右向量为 $\widetilde r_i=r_i/u_i$，代回归一公式后所有 $u$ 项消去，得原来的 $P$。固定区间的左、右端点分别为 $a,b$ 时，沿路权乘共同的 $u_b/u_a$，条件律在归一后也不变。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解答 16.4。** 取 $r=a$，有 $Tr=(\sum_i b_i a_i)r$，所以 $\lambda=\sum_i a_i b_i$（归一化 $r$ 不改变 $P$）。$P_{ij}=a_j b_j/\lambda$ 不依赖 $i$，故 $\pi_j=a_jb_j/\lambda$。在环的未归一化乘积中，每个位置 $i$ 出现一份 $a_i$ 与一份 $b_i$，所以单独乘上各位置的 $a_i b_i$。归一后是独立的同分布序列。也可由于 $P$ 各行同为 $\pi$，直接使用窗口公式。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解答 16.5。** $T^2=I$，因此偶数 $N$ 时 $Z_N=2$，奇数 $N$ 时 $Z_N=0$，后一情况下环律不存在。即使只看偶环，固定一个状态也会强迫全链逐格交替；远处的端点根据位置奇偶仍可决定窗口状态。严格正时的混合余量 $\varepsilon$ 在此为零，不能支持本章的收缩逻辑。双侧至少有两个条件一致的确定交替链，单纯有平稳分布并不等于边界影响已消失。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解答 17.1。** 记循环边集为 $E_{\mathrm{cyc}}$。每个正质量行的后继确定，所以 $\mathcal H(q)=0$，而 $I(q)=-(1/m)\sum_{(i,j)\in E_{\mathrm{cyc}}}\log P_{ij}$。$N$ 为 $m$ 的倍数时，从循环涉及的任一字母作首标号，得 $m$ 条带位置序列。它们各有权 $\bigl(\prod_{(i,j)\in E_{\mathrm{cyc}}}T_{ij}\bigr)^{N/m}$，除以 $Z_N$ 后的指数率为 $(1/m)\sum_{(i,j)\in E_{\mathrm{cyc}}}\log T_{ij}-\log\lambda$；归一式中 $\log r$ 沿闭循环消掉，确为 $-I(q)$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解答 17.2。** 两边缘都为 $(1/2,1/2)$，条件转移两行为 $(3/4,1/4)$ 和 $(1/4,3/4)$，所以
$$
\mathcal H(q)=-\tfrac34\log(3/4)-\tfrac14\log(1/4),\qquad I(q)=\log2-\mathcal H(q)>0.
$$
严格性来自条件转移并非均匀。独立配对各项 $1/4$，条件熵为 $\log2$、速率为零。两者虽然具有完全相同的单字母频率，却有不同的同字母连跳比例。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解答 17.3。** 四条序列为 $0011,0110,1100,1001$，也就是 $0011$ 的四个循环移位。确实，要求一条 $00$ 和一条 $11$，在四位环上使两个零相邻、两个一也相邻，于是只有这四种位置安排；两条跨字母边因此各出现一次。列表计数上界为 $2\cdot2!\cdot2!=8$。例如，可令起点 $0$、两份表都先 $0$ 后 $1$：走 $0\to0\to1\to0$ 时，$0$ 的表已经用尽而尚有 $1$ 的自回边未使用，因此无法完成。列表注入存在，但不是满射。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解答 17.4。** 唯一非零行的条件后继确定，故 $I(q)=-\log P_{ii}$。全为 $i$ 的环只有一个，其概率 $T_{ii}^N/Z_N$；由 $T_{ii}=\lambda P_{ii}$ 和压力式，它的对数除以 $N$ 趋于 $\log P_{ii}=-I(q)$。这里虽是配对空间的边界，也有显式构型见证这个指数。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解答 17.5。** 只在根为 $0$ 的行计算，条件后继确定为 $1$，形式的有限值为 $-\log P_{01}$。但矩阵的 $0$ 行和为 $1$，$0$ 列和为零，所以不平衡；任何环的实测表都满足 $q(0,1)=q(1,0)$。因此开集 $\{q:q(0,1)-q(1,0)>1/2\}$ 包含所给矩阵、却不交任何实测表，其概率始终零，正确速率应为无穷。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解 18.1。** 零个或四个负自旋时无畴壁；一个或三个负自旋时各有四种放置，每种两条畴壁。两个负自旋相邻有四种放置、两条畴壁，相对有两种放置、四条畴壁。因此
$$
P_4(z)=1+4a^2z+(4a^2+2a^4)z^2+4a^2z^3+z^4 .
$$
因 $z=0$ 不是根，除以 $z^2$，利用 $z^2+z^{-2}=u^2-2$，得到 $u^2+4a^2u+4a^2+2a^4-2=0$，故 $u=-2a^2\pm\sqrt2(1-a^2)$。这两个值在 $(-2,2)$，因为是 $-2$ 与 $\pm\sqrt2$ 按权 $a^2,1-a^2$ 作的严格凸组合。每个实值 $u$ 产生 $z^2-uz+1=0$ 的两个共轭根；根积一，因而都在单位圆上。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解 18.2。** 在 $0<t<\pi$，$e^{-2it}=-1$ 等价于 $t=\pi/2$。由（18.4），这要求 $\cos\theta_{j,N}=0$，等价于 $2j-1=N$，即 $N$ 为奇数；此时根由定理 18.2 为单根。独立地由 $P_N(z)=z^NP_N(1/z)$ 在 $z=-1$ 代入，得 $P_N(-1)=(-1)^NP_N(-1)$，奇数时必为零。这条对称性不能单独排除偶数时的根，偶数时无根来自精确角度式。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解 18.3。** 若 $a\to1$，畴壁权重趋于一，每个顶点可独立选择负自旋或不选，故 $P_N\to(1+z)^N$。同一极限中 $\kappa\to0$，所有 $t_{j,N}\to\pi/2$，根合到 $-1$。若 $a\to0$，有至少一条畴壁的构型权重趋零；环上无畴壁恰是全正或全负，所以 $P_N\to1+z^N$。此时 $\kappa\to1$，$t_{j,N}\to\theta_{j,N}$，而 $e^{-2iN\theta_{j,N}}=e^{-i(2j-1)\pi}=-1$；所得角度恰对应 $1+z^N$ 的全部 $N$ 个根。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解 18.4。** 对 $1\le j\le N$，
$$
\frac{j-\tfrac12}{N+1}
<\frac{j-\tfrac12}{N}
<\frac{j+\tfrac12}{N+1}.
$$
左边因分母较大而成立；右边交叉相乘后等价于 $j-\tfrac12<N$。乘 $\pi$ 得辅助角的严格交错。固定 $K$ 时，$\theta\mapsto\arccos(\kappa\cos\theta)$ 在 $(0,\pi)$ 上严格递增，故交错原样传到 $t$。固定 $K$ 正是使两套角度采用同一个递增变换的条件。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解 18.5。** 记 $\gamma_j=(j-\tfrac12)\pi$。由余弦式，$t_{j,N}\to t_*$。由中值定理存在介于二者之间的 $\xi_N$，使
$$
(t_{j,N}-t_*)\sin\xi_N
=\cos t_*-\cos t_{j,N}
=\kappa(1-\cos(\gamma_j/N)).
$$
此处 $\sin\xi_N\to a>0$，而 $N^2(1-\cos(\gamma_j/N))\to\gamma_j^2/2$，故所求为 $\kappa\gamma_j^2/(2a)$。这个二次速率衡量的是到 $i t_*$ 的距离；到实轴的距离是 $t_{j,N}$，趋向正的 $t_*$，并不衰减到零。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解 19.1。** 由均匀辅助角 $\theta$ 与 $t$ 的递增关系，$F(t)=0$ 当 $t<t_*$，$F(t)=\pi^{-1}\arccos(\cos t/\kappa)$ 当 $t_*\le t\le\pi-t_*$，再往上 $F(t)=1$。第一个四分位令 $\theta=\pi/4$，得到 $\arccos(\kappa/\sqrt2)$。令 $t=\pi/2$，$F=1/2$，故它是中位角；由（19.1）得该点密度 $1/(\pi\kappa)$。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解 19.2。** 比值意义下 $f_a(t_*+h)\sim\pi^{-1}\sqrt{a/(2\kappa)}\,h^{-1/2}$，且端点无原子。用首项的 $(1\pm\varepsilon)$ 倍夹住充分小的 $h>0$ 的密度并积分，得
$$
\nu([t_*,t_*+\delta])\sim \frac1\pi\sqrt{\frac{2a}{\kappa}}\sqrt\delta .
$$
（19.3）中压力减去边缘压力的首项系数为 $\sqrt{2a/\kappa}$，正好是此质量系数的 $\pi$ 倍。密度本身的首项是负二分之一次幂；要比较平方根系数必须先将密度积分成质量。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解 19.3。** 令 $\lambda_\pm(b)=\cosh b\pm\sqrt{\sinh^2 b+a^2}$。它们在零场的一阶导数为零，二阶导数为 $1\pm a^{-1}$，故 $\lambda_\pm''(0)/\lambda_\pm(0)=\pm a^{-1}$。由 $Z_N=e^{KN}(\lambda_+^N+\lambda_-^N)$ 及零场翻转对称性 $\mathbb E S_N=0$，
$$
\operatorname{Var}(S_N/N)
=\frac{Z_N''(0)}{N^2 Z_N(0)}
=\frac1{Na}\frac{(1+a)^N-(1-a)^N}{(1+a)^N+(1-a)^N}
=\frac{\tanh(N\operatorname{arctanh}a)}{Na}.
$$
若 $N a_N\to\lambda>0$，则 $a_N\to0$ 且 $\operatorname{arctanh}a_N/a_N\to1$，所以极限为 $\tanh\lambda/\lambda$。若 $\lambda=0$，利用 $\tanh u/u\to1$，并写成该比值乘 $\operatorname{arctanh}a_N/a_N$，得极限一。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解 19.4。** 写 $\gamma_j=(j-\tfrac12)\pi$。由 $\sin^2 t_{j,N}=a_N^2+(1-a_N^2)\sin^2(\gamma_j/N)$，第二项相对 $a_N^2$ 趋零。因此 $\sin t_{j,N}/a_N\to1$，而 $t_{j,N},t_{*,N}\to0$，两角都渐近于 $a_N$。再把平方差除成一次差：
$$
\sin t_{j,N}-a_N
=\frac{(1-a_N^2)\sin^2(\gamma_j/N)}{\sin t_{j,N}+a_N}.
$$
乘 $N^2 a_N$ 后右端趋于 $\gamma_j^2/2$。左端是 $(t_{j,N}-t_{*,N})\cos\xi_N$，其中 $\xi_N$ 在两角之间，故 $\cos\xi_N\to1$。所求极限即 $\gamma_j^2/2$；两角不只同阶，它们的比也趋于一。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解 19.5。** 给定一组墙键，从任一顶点任选自旋方向，沿环逐键传播：遇到墙翻转，没墙不翻转。回到原顶点必须与初值一致，因此墙数必须偶数；每个偶数墙集合恰给两种构型。于是
$$
\Pr(W=2r)=\frac{2\binom N{2r}a_N^{2r}}{(1+a_N)^N+(1-a_N)^N}
\longrightarrow
\frac{\lambda^{2r}}{(2r)!\cosh\lambda}.
$$
式中分母用二项式展开剔除奇数项，亦可直接由零场转移矩阵得到。极限概率在偶数上求和为一，所以逐点极限就是一个完整的极限分布：先用有限前缀涵盖任意接近一的极限质量，再对该前缀取极限即可控制尾部。$\lambda>0$ 时这是参数 $\lambda$ 的 Poisson 分布条件于偶数；$\lambda=0$ 时全质量在零。普通的正参数 Poisson 分布会给奇数非零概率，而周期边界严格禁止奇数道墙。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

$q=2$、$p=1-e^{-2K}$。只有一条边时空图有两个连通块、开边图有一个，故开边概率为
$$
\frac{2p}{4(1-p)+2p}=\frac{1-e^{-2K}}{1+e^{-2K}}=\tanh K.
$$
按 (20.3) 这就是两个自旋的相关。直接枚举时，两种同号配置各重 $e^K$、两种异号各重 $e^{-K}$，所以自旋乘积的平均为 $(e^K-e^{-K})/(e^K+e^{-K})$，同样得到 $\tanh K$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

树上 $k(A)=|V|-|A|$，因此权重可写成公共因子 $q^{|V|}$ 乘各边的独立因子，开边的因子是 $p_e/q$、关边的因子是 $1-p_e$。归一化给每条边的开概率 $\widetilde p_e=p_e/[p_e+q(1-p_e)]$。若 $\mathcal P(u,v)$ 是两点间唯一的路径，连通事件恰是其中所有边都开，故同色概率为
$$
1/q+(1-1/q)\prod_{e\in\mathcal P(u,v)}\widetilde p_e.
$$
其余边既不能提供另一条路径，又与这条路径上的边独立，所以被求和归一化掉。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

各边 $p=1/2$，所以所有配置共有因子 $1/8$，只需列 $2^{k(A)}$。空图权重 $8$；恰一条边的三种配置各重 $4$；恰两条边的三种配置各重 $2$；全开权重 $2$。总和为 $28$。点一与二连通的配置是只开直接边（重 $4$）以及任意开至少两条边（重 $6+2$），故概率 $12/28=3/7$。直接边开的配置是只开它、开包含它的两条边、全开，总权重 $4+4+2=10$，故概率 $5/14$。差额正是直接边没有打开但绕另外两条仍能通的概率。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

将两个端点预先接成一个边界顶点，留下中点与边界间两条平行边。此时舍去共同的边因子，空图权重 $2^2=4$；三个非空边集都连通，各重 $2$。故中点连到边界的概率为 $(3\cdot2)/(4+3\cdot2)=3/5$，这就是正边界下的中点自旋期望。仅固定左端点时没有额外合并，开边分布仍是自由树的边分布，中点连到这个端点只需打开左边，概率为 $\widetilde p=(1/2)/[(1/2)+2(1/2)]=1/3$。第二个固定端点确实加强了正的影响。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

随机簇的关边权重为 $3^2(1/3)=3$、开边权重为 $3(2/3)=2$，故 $Z_{\rm RC}=5$。由 $1-p=e^{-J}=1/3$ 得 $e^J=3$，所以 $Z_{\rm P}=3\cdot5=15$。开边概率 $2/5$，式 (20.3) 给同色概率 $1/3+(2/3)(2/5)=3/5$。按原色配置枚举，三个同色配置各重三，六个异色配置各重一，合计 $15$，同色概率 $9/15$，与连通计算相同。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

另两条边全开才使被更新边的两端绕路相通，此时开概率为 $p=1/2$。恰开一条或全关时两端仍不连通，开概率都为 $(1/2)/[(1/2)+2(1/2)]=1/3$。当 $q=1$，后一种公式也给 $p$，连通与否不再改变权重；实际上这时 $q^{k(A)}\equiv1$，整个分布就是独立开边。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

对同一份其它边配置，已连通时开概率 $p_e$ 与 $q$ 无关；未连通时分母 $p_e+q(1-p_e)$ 随 $q$ 增大，所以开概率不增。由于 $q\ge1$ 时概率也随其它边增加不减，用同一批均匀数、让较大的 $q_2$ 那张图处在下方，从空图开始即可逐步保持包含关系。完整轮的两条有限链均趋于各自的随机簇律，比较保留到极限。只有通过条件染色解释自旋时才要求整数 $q$；边的权重 $q^{k(A)}$ 和条件概率公式对实数 $q\ge1$ 都有意义。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

令 $a=\Pr(e\in A)$。式 (21.3) 给的是同一个指示量的方差 $a(1-a)$。因为所有边的 $p\in(0,1)$、$q\ge1$ 有限，任一配置权重均正，故 $0<a<1$，导数严格为正。反过来，在自由树上取两个点，其唯一路径不经过 $e$，则连通事件只依赖路径边；根据上一章的树边独立性，它和 $e$ 的开关独立，协方差及导数都为零。正关联只保证非负，不保证所有响应都严格。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

两顶点连通恰当且仅当至少有一条边打开。用 $\widetilde p=1/3$ 的独立下界，概率为 $1-(2/3)^2=5/9$；用 $p=1/2$ 的独立上界，概率为 $1-(1/2)^2=3/4$。直接枚举时空图两块、权重 $4$，三个非空边集一块、各重 $2$，公共边权因子相同可约掉。因此精确连通概率为 $6/10=3/5$，确实落在 $5/9$ 与 $3/4$ 之间。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

按练习 20.3 两条边各自打开的概率是 $5/14$。两条同时开只有刚好这两条和全开的两种配置，总权重 $2+2=4$，所以共同开概率 $4/28=1/7$。协方差为
$$
1/7-(5/14)^2=(28-25)/196=3/196>0 .
$$
树中不同边独立，协方差为零。两条边开通的指示函数都随边集增加不减；(21.2) 只要求协方差非负，树上的等号与三角形上的严格正值都符合该结论。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

若 $A$ 未取全圈，则它是森林，$k_G(A)=n-|A|$。若取全圈，则 $k_G(A)=1$。因此
$$
 Z_G(q,v)=(q+v)^n-v^n+qv^n=(q+v)^n+(q-1)v^n.
$$
对偶中，全闭权为 $q^2$，其余边状态都只有一个连通块，故
$$
 Z_{G^*}(q,q/v)=q^2+q[(1+q/v)^n-1].
$$
在原圈上 $|V|=|E|=n$，(22.3) 的比例因子是 $v^n/q$。乘回后恰得到直接算出的 $(q+v)^n+(q-1)v^n$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

给定所有其它边后，桥的两端一定未通，所以开边使连通块数减少一个，其条件开关赔率恒为 $v/q$，开边概率为 $v/(q+v)$。因为这一条件概率不依赖其余配置，平均后仍是原图的边缘概率。对偶的环无论开关都不改块数，开关赔率为 $v^*$，概率为 $v^*/(1+v^*)=q/(q+v)$，恰为原桥关闭的概率。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

自对偶赔率 $v=\sqrt4=2$。桥的开边概率为 $v/(q+v)=2/6=1/3$，环的开边概率为 $v/(1+v)=2/3$。其和等于一，正是边数二的一半。两概率不必各为二分之一，因为球面对偶的重标号把桥和环相交换，保律的是「取补集再重标号」的整个操作。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

原赔率为 $v=(3/5)/(2/5)=3/2$。对偶赔率 $v^*=2/(3/2)=4/3$，对应 $p^*=(4/3)/(1+4/3)=4/7$，不是 $2/5$。再对偶一次赔率回到 $2/(4/3)=3/2$；由赔率转回参数便恢复 $3/5$。取补边时除有开关，还要照顾配分权中的连通块因子。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

网格有三行三列交点，共 $9$ 个顶点。横竖各 $3$ 条线，每条分两边，因此总边数为 $12$。四个单位方面加一个外部面，共 $5$ 面；也符合 $9-12+5=2$。对偶每面化为一个顶点，故只有 $5$ 个顶点，与原图的 $9$ 个不相等。代入自对偶参数只说明赔率在对偶变换下不变，图本身并没有变成同一张。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

先把前两条折合为 $u=v_1v_2/(q+v_1+v_2)$。再与第三条串联，得到
$$
 \frac{uv_3}{q+u+v_3}
 =\frac{v_1v_2v_3}{q^2+q(v_1+v_2+v_3)+v_1v_2+v_1v_3+v_2v_3}.
$$
分母在三个赔率中完全对称，所以从另一端先消去一节也给同一结果。传递时分子中的三个因子对应原内部终端连通需要三条边全开。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

一条两边路径连通的概率为 $p^2$，两条路径用不同边，故端点概率为 $1-(1-p^2)^2=2p^2-p^4$。不动点条件因式分解成
$$
 p^4-2p^2+p=p(p-1)(p^2+p-1)=0 .
$$
所以 $(0,1)$ 中唯一解为 $(\sqrt5-1)/2$。用赔率，$q=1$ 时 (23.2) 改写为 $v^3-2v-1=(v+1)(v^2-v-1)=0$，正根是 $(1+\sqrt5)/2$；换回 $p=v/(1+v)=1/v$，恰等于前一结果。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

第一层中一条串联路径的等效赔率为 $s=2^2/(4+2\cdot2)=1/2$，两路径并联给 $H(2)=1+1/4=5/4$，所以连通概率为 $(5/4)/(4+5/4)=5/21$。因 $H(2)<2$ 且固定点唯一，$v_*>2$；继续迭代将趋零，故终端概率也趋零。$v=2$ 确是 $q=4$ 时使对偶赔率相同的值，但这个分层网络的端点换元不等于对偶变换，也不是在自对偶无限格点上求临界点。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

写 $R(v)=H(v)/v$。证明中算得 $R'(v)>0$，且 $R(v_*)=1$。由 $H'=R+vR'$，
$$
 H'(v_*)=1+v_*R'(v_*)>1.
$$
取 $\delta=(H'(v_*)-1)/2>0$。导数连续，故存在 $0<\varepsilon<v_*$，使 $|v-v_*|<\varepsilon$ 时 $H'(v)>1+\delta$。对 $v$ 与 $v_*$ 用中值定理，得 $|H(v)-v_*|\ge(1+\delta)|v-v_*|$，只要 $v\ne v_*$ 就严格放大。这是局部的一步比较；以后若已离开该邻域，就用定理中全局的上下分流，而不套同一个局部常数。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

固定外部后，内部全闭、只开第一边、只开第二边的权因子分别是 $3,1,2$，和为 $C_0=6$。两边都开时，若外部原已相连，不另减外部块数，附加权为 $1\cdot2=2$，总因子为 $8$；若外部原本不通，需额外乘 $1/3$，总因子为 $6+2/3=20/3$。按等效规则，赔率是 $C_1/C_0=2/6=1/3$。外部已连时总因子为 $6(1+1/3)=8$，未连时为 $6(1+(1/3)/3)=20/3$，与直接枚举一致。

</div>

## 第二十四章

[返回第二十四章习题](24_curie_weiss_spinodal_and_free_energy_barrier.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1。** $\beta^{-1}=3/4$，故 $m_s=\sqrt{1-3/4}=1/2$。于是
$$
h_{\rm sp}=\frac43\frac12-\operatorname{arctanh}(1/2)
=\frac23-\frac12\log3.
$$
从积分式 $\operatorname{arctanh}(1/2)=\int_0^{1/2}(1-u^2)^{-1}du$ 看，被积函数在右端等于 $4/3$、其余位置严格小于 $4/3$，故该积分严格小于 $(1/2)(4/3)=2/3$，得到正号。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2。** 此时 $m_s=1/\sqrt2$，$h_{\rm sp}=\sqrt2-\operatorname{arctanh}(1/\sqrt2)$。零场的负峰和正峰等高；开弱正场后，负峰和中间谷仍不同，但负峰低于正峰。沿着 $h$ 增加，负峰在左外段向右移（$B_\beta'>0$），中间谷在内段向左移（$B_\beta'<0$）。在 $h=h_{\rm sp}$，两者到达同一磁化 $-1/\sqrt2$；此处 $\Phi'$ 虽为零，但两侧都正，不再是局部极大。更强正场没有负侧临界点。合并点在 $(h,m)$ 平面中的坐标是 $(\sqrt2-\operatorname{arctanh}(1/\sqrt2),-1/\sqrt2)$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3。** 两个峰各满足 $\partial_m\Phi=0$，所以沿临界点曲线，$D'(h)=\partial_h\Phi(m_+)-\partial_h\Phi(m_-)=m_+-m_->0$。零场的两峰因翻转对称而等高，且两个极大点分支可连续接到零场，所以 $D(0)=0$，弱正场下两峰差增大。相比之下 $\Delta'(h)=m_--m_0<0$。前者比较两个峰，后者比较负峰与局部谷；两种高度差并非一个量。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4。** 此时 $K=8/9$。写 $\delta=h_{\rm sp}-h$，从交点方程得到两临界点距离 $2\sqrt{\delta/K}+O(\delta)=(3/\sqrt2)\sqrt\delta+O(\delta)$。取 $u=\sqrt{\delta/K}$，二次近似给
$$
\int_{-u}^u(\delta-Kx^2)\,dx=2u\delta-\frac23 K u^3
=\frac{4}{3\sqrt K}\delta^{3/2}=\sqrt2\,\delta^{3/2}.
$$
这一积分还包括被积函数的典型高度 $\delta$；仅看临界点的间距只能看见半次幂，并不能得到势垒的三半次幂。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5。** 对 $B_\beta(m_-(h))=h$ 求导，得 $dm_-/dh=1/B_\beta'(m_-)$。在 $x=m_-+m_s=-\sqrt{\delta/K}+O(\delta)$ 处，
$$
B_\beta'(m_-)=-2Kx+O(x^2)=2\sqrt{K\delta}+O(\delta).
$$
所以 $dm_-/dh\sim (2\sqrt{K\delta})^{-1}$。在正侧，$m_+$ 随 $h$ 趋向右外单调段上的唯一根 $\bar m>m_s$，它仍严格小于一且 $B_\beta'(\bar m)>0$；响应趋于有限正常数 $1/B_\beta'(\bar m)$，不会发散。

</div>

## 第二十五章

[返回第二十五章习题](25_magnetization_birth_death_and_metastable_passage_time.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1。** $m_0=-1,m_1=0$，故 $\lambda_0=2p(h-\beta/2)$、$\lambda_1=p(h+\beta/2)$。由两格点权重相除，$w_1/w_0=2e^{-\beta+2h}$。从 $1$ 到 $2$ 的式（25.2）只含 $k=1$，给
$$
\mathbb E_1\tau_2
=\frac{w_0+w_1}{\lambda_1w_1}
=\frac{1+\tfrac12 e^{\beta-2h}}{p(h+\beta/2)}.
$$
权重 $w_0$ 所对应的贡献来自从状态一退回状态零再向上走的可能性，不能只用第一次向上跳的单一速率。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2。** 此时 $p=1/2$，$\lambda_k=(4-k)/2$，权可取未乘 $2^{-4}$ 的二项数。两个需要的参数为 $\lambda_0=2,\lambda_1=3/2$，两个权重是 $w_0=1,w_1=4$。所以
$$
\mathbb E_0\tau_2=\frac{1}{2}+\frac{1+4}{(3/2)\cdot4}=\frac{4}{3}.
$$
若走到一只正自旋，仍可能以速率 $\nu_1=1/2$ 跳回零，第二项便是 $5/6$ 而不是只等待上行所设想的 $1/\lambda_1=2/3$。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3。** 权重的熵界和 $\lambda_k$ 的多项式界仍适用。沿 $y\in[m_-,t]$，$\max_{x\le y}\Phi(x)=\Phi(m_-)$，而 $\Phi(y)$ 严格递减。所以最大的差是 $\Phi(m_-)-\Phi(t)$；下界可用靠近 $m_-$ 的 $j$ 和 $\ell_n-1$ 对应的 $k$ 直接逼近。由于 $t<m_0$ 且 $\Phi(t)>\Phi(m_0)$，这个指数严格小于完整过谷的指数 $\Delta(h)$。到达前坡上的一个目标比到达谷后目标容易，因为还没逼近最稀少的磁化格点。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4。** 每个速率都除以 $n$，所以详细平衡的每条边两边同时除以 $n$，平稳分布不变。式（25.2）的每项分母都多一个比例 $1/n$，所以平均首达时间乘以 $n$；也可理解为同样的跳转序列等得更久。对数除以 $n$ 后只多 $(\log n)/n\to0$，指数率不变。这不表示时钟选择无关紧要，只表示这两个时钟之间的差异属于指数以下的尺度。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5。** 零场两峰等高，峰间的谷在 $0$；之前的最大值分析仍给最大差 $\Phi_{\beta,0}(-m_\beta)-\Phi_{\beta,0}(0)$。可用逼近 $-m_\beta,0$ 的格点作下界，其他候选差不超过它，故这是同一热浴时钟的指数率。对有限系统，翻转全部自旋对应 $k\mapsto n-k$。因 $h=0$、$p(-z)=1-p(z)$，有 $\lambda_k=\nu_{n-k}$、$\nu_k=\lambda_{n-k}$，所以翻转后整条运行连同各次等待时间都具有镜像分布。将两端格点同时镜像，有限首达时间的分布与均值均不变。

</div>

## 第二十六章

[返回本章习题](26_ising_even_subgraphs_and_integer_random_currents.md#习题)。

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 无非空偶边子图，所以共同分母为一。对源 $\{1,4\}$，唯一边子集是整条路径，权重 $(1/2)(1/3)(3/4)=1/8$。对源 $\{2,4\}$，选择第二与第三条边，权重 $1/4$。对四个奇点，最外面的两条边必须选中，再选中间边会把两个内部顶点的度变偶，故唯一子集为 $\{12,34\}$，权重为 $(1/2)(3/4)=3/8$。也可从它与任一同源子集的对称差必为空来验证唯一性。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 偶子图只有空图和整环，归一前配分函数的边因子之和为 $1+(1/2)^4=17/16$。相邻点的两弧长 $1,3$，分子为 $1/2+1/8=5/8$，给 $10/17$；对角点的弧都长 $2$，分子为 $2(1/2)^2=1/2$，给 $8/17$。不能只取较短信路，或以未归一的两弧和当成相关值。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 空源要求边重数偶，权重和为 $\sum_{j\ge0}K^{2j}/(2j)!=\cosh K$，其中零项权重一，因此 $\Pr(n=0)=1/\cosh K$。两侧皆源要求边重数奇，和为 $\sinh K$，次数一的权重 $K$ 给 $\Pr(n=1)=K/\sinh K$。若 $K=0$，正概率的重数只剩零，空源条件仍存在且取零的概率为一；奇源的事件质量为零，不能归一化它。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** $bc$ 的 $t$ 值为零，只需保留 $ab$ 与 $cd$，除空集没有偶子图。两点源 $\{a,d\}$ 将一个奇点留在每个正边分量里，无法由正权边集产生，故相关为零。四点源在每个分量恰为两个：唯一正权子集为 $\{ab,cd\}$，相关为 $\tanh K_{ab}\tanh K_{cd}>0$。有形式上连通的原图不足以产生两点正相关，关键是正权边。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 任取 $\partial F=\{x,y\}$，按每个分量的奇点数为偶，$x,y$ 同在一个分量，因此存在一条简单路径 $\gamma\subseteq F$。令 $J=F\setminus\gamma$，则 $\partial J=\varnothing$ 且 $t(F)=t(\gamma)t(J)$。固定路径时，这个变换把所有包含它的同源子集映到若干与其边不重合的偶子图。按所有路径求和会将每个 $F$ 至少算一次；再把内层放宽到所有偶子图，因为权重非负，所以
$$
 \sum_{\partial F=\{x,y\}}t(F)
 \le\sum_{\gamma} t(\gamma)\sum_{\partial J=\varnothing}t(J).
$$
除分母即得。树上路径唯一，唯一偶子图为空，包含路径的源子集也唯一，因此没有过计或放宽，恰取等。

</div>

## 第二十七章

[返回本章习题](27_random_current_switching_and_truncated_four_point.md#习题)。

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 初始应染 $ab$ 为红、$bc$ 为蓝，两色奇点分别为 $a,b$ 与 $b,c$。第二色源集为 $\{b,c\}$，选择标签边集 $Q$ 只含 $bc$ 的那个副本。切换后两条边都红，蓝色为空。红色在 $b$ 有度二、在 $a,c$ 有度一，所以源为 $\{a,c\}$；蓝色源为空。总流仍各有一条边，切换逆操作就是再翻一次同一条 $bc$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** 四个总源点是 $a,b,c,d$。若蓝色源要求 $\{a,c\}$，它在分量 $ab$ 与 $cd$ 内各只要求一个奇点，违背分量内奇点数偶；因此不可能。若蓝色源为 $\{a,b\}$，把 $ab$ 染蓝、$cd$ 染红即可，红色源为 $\{c,d\}$，等于总源对称差蓝源。可见只是规定蓝源有两个点还不够，得检查这两个点在总流支撑中是否相连。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 空源约束下，每份流的重数只能为偶，取零概率 $1/\cosh K_{xy}$。总流断开恰当两份都取零，概率为 $1/\cosh^2 K_{xy}$。所以连接概率是 $1-\cosh^{-2}K_{xy}=\tanh^2 K_{xy}$。树上相关 $\langle\sigma_x\sigma_y\rangle=\tanh K_{xy}$，故正是其平方。这里两份流都没有奇源，仍可借重数为正且为偶的边连上，不能只画奇重数边。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 四源唯一奇边子集为 $\{ab,cd\}$，故 $\langle\sigma_U\rangle=t_1t_3$。第一对乘积为 $t_1t_3$，第二对为 $(t_1t_2)(t_2t_3)$，第三对为 $(t_1t_2t_3)t_2$。相减得
$$
\mathcal U_4=t_1t_3-t_1t_3-2t_1t_2^2t_3
           =-2t_1t_3t_2^2 .
$$
在源为 $U$ 的流里，外两边重数为奇，因此已连接 $(a,b)$ 与 $(c,d)$；中边为偶。空源流的所有重数也为偶。两份流独立，故中边至少出现一次的概率为 $1-(1/\cosh K_{bc})^2=t_2^2$，这恰是四点全连概率。代 (27.6) 的归一化版本给出同一结果。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 树的路径公式给 $\langle\sigma_a\sigma_c\rangle=t_1t_2$，而 $\partial_{K_{bc}}\tanh K_{bc}=1-t_2^2$，所以直接导数为 $t_1(1-t_2^2)$。取 $A=\{a,c\},B=\{b,c\}$，共同顶点 $c$ 出现两次，在 $\sigma_A\sigma_B$ 中化为 $1$，故 $A\triangle B=\{a,b\}$。协方差为
$$
\langle\sigma_a\sigma_b\rangle
   -\langle\sigma_a\sigma_c\rangle\langle\sigma_b\sigma_c\rangle
 =t_1-(t_1t_2)t_2=t_1(1-t_2^2),
$$
一致且非负。这也检验式 (27.3) 不需要 $A,B$ 不相交。

</div>

## 第二十八章

[返回本章习题](28_ising_nonnegative_fields_and_auxiliary_spin.md#习题)。

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** 原模型 $Z_h=e^h+e^{-h}=2\cosh h$，磁化为 $(e^h-e^{-h})/(e^h+e^{-h})=\tanh h$。增广图两点一边，共四个构型，两同号、两异号，故 $Z^+=2e^h+2e^{-h}=2Z_h$。增广开边的权重为 $p$，闭边时多一个自由簇所以权重为 $2(1-p)$。令 $p=1-e^{-2h}$，开边概率
$$
 \frac{p}{p+2(1-p)}=\frac{1-e^{-2h}}{1+e^{-2h}}=\tanh h,
$$
正好是单自旋的磁化。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** 增广图是两条辅助边组成的小树，因为树上 $k(\omega)-1$ 等于闭边数，故权重按边拆成开时的 $p_i$ 和闭时的 $2(1-p_i)$；归一化也按边分开，因此打开事件独立，各自概率 $s_i=\tanh h_i$。两自旋要在增广图中连通，只能两条辅助边都开，所以两点相关为 $s_1s_2=m_1m_2$。这并不表示原图两自旋相互作用，反而与原图上二者独立一致。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** 路径 $i-j-\star$ 上，$i$ 连鬼点必须两边都开，概率 $\tanh K\tanh h$；$j$ 连鬼点只要求辅助边开，概率 $\tanh h$；$i,j$ 相连只要求原边开，概率 $\tanh K$。删除辅助边相当于取 $h=0$，使前两种事件概率降零，原边仍是同耦合的树边，故最后一种概率不变。这个“不变”用到了路径结构，在有其他绕道的增广图不能逐字照搬。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** $\star,a,b$ 所在簇的符号固定 $+1$，而 $c,d$ 同在一个自由簇，记其共同符号为 $S$，等概率为 $\pm1$。所以 $\sigma_a\sigma_c\sigma_d=S^2=1$，条件期望是一；$\sigma_a\sigma_c=S$，条件期望为零。固定簇不存在正负平均，因此出现奇数次也不造成消去；偶数条件只约束自由簇。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** 原图没有耦合，自旋独立，故两点相关为 $\tanh h_1\tanh h_2<0$。连接概率按定义不能为负。若照辅助边操作，负场对应的 $p=1-e^{-2h}$ 为负，不能当作开边概率，非负随机流权也不再由齐次公式给出。这里失败的是正权表达的前提，不是两自旋的期望或条件自旋本身无法计算。

</div>

## 第二十九章

[返回本章习题](29_ghost_disconnection_current_covariances_and_susceptibility.md#习题)。

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解。** $i=j$ 时合并源集 $U=\varnothing$，双流均为空源。单辅助边在每份流里重数偶，取零的概率 $1/\cosh h$，两份独立，故总图断开概率 $1/\cosh^2 h$。式 (29.3) 前面的相关 $\langle\sigma_i^2\rangle_h=1$；所得恰为 $C_h(i,i)=1-\tanh^2h$，也等于 $d(\tanh h)/dh$。场为零时同一公式取值一。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解。** 记 $t=\tanh K,s=\tanh h$。上章给 $m_i=ts$，故 $\partial_hm_i=t(1-s^2)$。按 (29.3)，源为 $\{i,j\}$ 的流在增广路径上要求原边 $ij$ 为奇、辅助边 $j\star$ 为偶；空源流两边都偶。于是 $i,j$ 总相连，而不连鬼点当且仅当辅助边在两流中都取零，概率 $(1/\cosh h)^2=1-s^2$。再乘上两点相关 $t$，与导数同值。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解。** 去除 $\cosh K\cosh h_i\cosh h_j$ 的共同因子后，权重展开为 $(1+t\sigma_i\sigma_j)(1+s_i\sigma_i)(1+s_j\sigma_j)$。对两个自旋求和只保留每项偶次，得到共同分母 $D=1+t s_i s_j$。乘上相应自旋前因子再取偶次，给
$$
 m_i=\frac{s_i+t s_j}{D},\qquad m_j=\frac{s_j+t s_i}{D},\qquad
 \langle\sigma_i\sigma_j\rangle_h=\frac{t+s_i s_j}{D}.
$$
相减时通分到 $D^2$，分子
$$
 (t+s_i s_j)D-(s_i+t s_j)(s_j+t s_i)
   =t(1-s_i^2)(1-s_j^2),
$$
故截断关联为 $t(1-s_i^2)(1-s_j^2)/D^2\ge0$。令一侧场为零正好回到上一题。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解。** 每颗自旋均值 $\tanh h$、方差 $1-\tanh^2h$，又彼此独立，故 $\operatorname{Var}(M)=N(1-\tanh^2h)$，每点磁化率 $\chi_N=1-\tanh^2h$。若误把普通两点相关求和除以 $N$，对角每项是一，非对角每项是 $\tanh^2h$，会得到 $1+(N-1)\tanh^2h$，比真值多 $N\tanh^2h$。多出来的是总磁化均值平方除以 $N$，并非物理波动。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解。** 此时 $H_i\ge2$，从 (29.5) 得 $m_i\ge\tanh2>0$，故
$$
 C_h(i,i)=1-m_i^2\le\operatorname{sech}^2 2\le4e^{-4}.
$$
对其他 $j$，由 Cauchy–Schwarz 与 $1-m_j^2\le1$，
$$
 0\le C_h(i,j)\le\sqrt{1-m_i^2}\le\operatorname{sech}2\le2e^{-2}.
$$
两界都只依赖点 $i$ 的局部场盈余，与 $i,j$ 相隔多少条边无关。不能从这个一致幅度上界推出更远时必更小；空间衰减是另外需要推导的结论。

</div>

## 第三十章

[返回第三十章习题](30_lee_yang_circle_theorem_by_disk_contractions.md#习题)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解。** 同变量多项式是 $z^2+2tz+1$，解得 $z=-t\pm i\sqrt{1-t^2}$。当 $0<t<1$ 时有两个不同的共轭根，模均为一；无耦合 $t=1$ 时在 $-1$ 处为二重根。有限正耦合给 $t=e^{-2J}>0$，不会恰等于零；在 $J\to+\infty$ 的形式极限 $t\to0$，多项式变成 $1+z^2$，根趋于 $\pm i$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解。** 分别翻转左端、中间、右端时，跨割权为 $s,st,t$。记 $\gamma=s+st+t$，由补集对称，两点翻转的总权同样为 $\gamma$。无翻转、全翻转权均为一，因此
$$
      F_3(z)=1+\gamma z+\gamma z^2+z^3
           =(1+z)(1+(\gamma-1)z+z^2).
$$
$0<\gamma\le3$，故 $-1<\gamma-1\le2$。第二个因子的根满足 $z+z^{-1}=1-\gamma\in[-2,2]$，可写为一对单位圆点（端点允许重根）。第一个根 $-1$ 也在圆上。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解。** 左边因子写成 $A_1+B_1u$，其中 $A_1=1+sz_1,B_1=s+z_1$；右因子为 $A_2+B_2v$，其中 $A_2=1+tz_3,B_2=t+z_3$。关于 $u,v$ 的常数项是 $A_1A_2$，$uv$ 的系数是 $B_1B_2$。合并中点变量为 $z_2$ 后得到
$$
      (1+sz_1)(1+tz_3)+z_2(s+z_1)(t+z_3).
$$
只出现 $u$ 或只出现 $v$ 的项被去掉，它们表示中点在两条边的自旋副本一个翻转、一个不翻转，不对应任何真实的三点配置。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解。** 两根是 $-t-\sqrt{t^2-1}$ 与 $-t+\sqrt{t^2-1}$，都为负实数。前者绝对值 $t+\sqrt{t^2-1}>1$；两根乘积为一，故后者绝对值是其倒数，严格小于一。此处把铁磁条件改成 $t>1$，所以原来边模长比较的符号反了，不能沿用圆盘非零结论。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解。** 取 $z_1=1/2$，把边因子看作 $z_2$ 的一次式，其根为 $-(1+tz_1)/(t+z_1)=-5/4$，绝对值大于一。由 $|e^{-2h_v}|=e^{-2\operatorname{Re}h_v}$，第一场实部正，第二场实部负；例如 $h_1=(\log2)/2$、$h_2=-(\log(5/4))/2+i\pi/2$。第二场并不是实数。若两个 $h_v$ 都是实数，则两个 $z_v$ 都正，所有配置项均正，所以即使实场符号不同也不会为零。

</div>

## 第三十一章

[返回第三十一章习题](31_zero_measures_and_field_analyticity.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解。** 无耦合时所有翻转集合权为一，$F_N(z)=(1+z)^N$，于是所有零点都在 $-1$ 且 $\rho_N=\delta_{-1}$。用 (31.2) 得 $m_N(h)=(1-z)/(1+z)=\tanh h$；用 (31.4)，$\chi_N(0)=4/|1-(-1)|^2=1$。后者与 $\tanh h$ 在零的导数完全一致。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解。** 两个根的积为一、和为 $-2t$，倒数和也为 $-2t$，故 $a_{2,1}=-t$。于是 $g_2(z)=tz+O(z^2)$，而 (31.2) 给 $m_2(h)=1-2tz+O(z^2)$。两个根实部都是 $-t$，所以 $|1-\zeta|^2=2+2t$；按 (31.4)，$\chi_2(0)=4/(2+2t)=2/(1+t)$。即使 $t=1$ 两根重合，按重数平均也给同一个结果。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解。** 对数尾绝对值被 $\sum_{k>K}r^k/k$ 控制，故最多 $r^{K+1}/((K+1)(1-r))$。磁化展开为 $1+2\sum_{k\ge1}a_{N,k}z^k$，同样截断的尾不超过 $2r^{K+1}/(1-r)$。两者都随 $K$ 指数降，但对数还多一个 $1/(K+1)$ 因子；越接近单位圆，单凭系数界给出的 $1/(1-r)$ 就越大。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解。** 因子 $1+z^m$ 的根为 $e^{i(2k+1)\pi/m}$，最近的角距离是 $\pi/m$；其余根在 $-1$，不更近。对实外场，用 $F_N$ 的两个因子并合进 $h$ 项，得到
$$
  p_N(h)=(1-m/N)\log(2\cosh h)+N^{-1}\log(2\cosh(mh)).
$$
第二项的绝对值不超过 $(m|h|+\log2)/N$，故极限为 $\log(2\cosh h)$。有限磁化是 $(1-m/N)\tanh h+(m/N)\tanh(mh)$，极限是 $\tanh h$，没有跳变。可是 $\chi_N(0)=1-m/N+m^2/N\to2$；极限磁化在零处的导数只有一。缺乏统一缺口时，即便一阶磁化很平顺，仍不能无条件交换极限和二阶求导。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解。** 写 $M_N(u)=\int(1+u/\zeta)/(1-u/\zeta)\,d\rho_N$。在实段 $z=e^{-2h}\le u\le1$ 上有 $|1-u|\le1-e^{-2h}<2h<\delta/2$，故 $|u-\zeta|\ge\delta-|1-u|>\delta/2$。对 $u$ 求导，$|M_N'(u)|\le\int 2/|u-\zeta|^2\,d\rho_N\le8/\delta^2$。由自旋翻转，$M_N(1)=m_N(0)=0$；沿这条实段积分导数得到 $|m_N(h)|\le(8/\delta^2)(1-z)\le16h/\delta^2$。

</div>

## 第三十二章

[返回第三十二章习题](32_lee_yang_angular_mass_and_spontaneous_magnetization.md#习题)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解。** 置 $z=e^{-s}$，并写 $\cos\theta=\operatorname{Re}\zeta$。Poisson 核分母是 $1-2e^{-s}\cos\theta+e^{-2s}$；分子是 $1-e^{-2s}$。除以 $2e^{-s}$ 后分别得 $\cosh s-\cos\theta$ 与 $\sinh s$。分母随角度增加，故最大值在零处，为 $\sinh(2h)/(\cosh(2h)-1)=\coth h$；最小值在 $\pi$ 处，为 $\tanh h$。最大值按 $1/h$ 发散：只在固定的正场上，整个角区间的核才可用有限常数控制。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解。** 密度非负且积分为一。代入几何级数，余弦正交性使所有 $k\ne1$ 的修正项积分为零；$k=1$ 时 $\int_0^\pi\cos^2\theta\,d\theta=\pi/2$，故 $\mathcal M_s=1+2ae^{-s}$。积分密度也给
$$
       A(t)=\frac{t+2a\sin t}{\pi}
              =\frac{1+2a}{\pi}t+O(t^3).
$$
因此 $\mathcal M_{0+}=1+2a$，与 (32.5) 相符。若 $a>0$，每个有限正 $s$ 都有 $\mathcal M_s>1$，与自旋上界不相容；$-1/2\le a\le0$ 不违反此上界，但仅由这个条件不能断言可实现。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解。** 直接在 (32.3) 取 $\alpha=1$、$c=0$。也可逐段估计：任给 $\epsilon>0$，取 $\delta>0$ 使 $A(t)\le\epsilon t$ 对 $0<t<\delta$ 成立。由 (32.4) 及该式证明中的分母界，小角积分至多
$$
      C\epsilon\int_0^\delta \frac{s t^2}{(s^2+t^2)^2}\,dt
        \le C\epsilon\int_0^\infty\frac{u^2}{(1+u^2)^2}\,du .
$$
在 $t\ge\delta$ 的积分和端点项为 $O_\delta(s)$，因为分母离零有正距离。先令 $s\downarrow0$，再令 $\epsilon\downarrow0$。只用到了 $A(t)/t\to0$，从未要求余量还能由某个严格更高次的幂控制。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解。** 按重数计，$k/N\le A_N(t)$。结合 (32.2) 即得 $k/N\le(\cosh t-\cos t)/\sinh t$。若 $0<t\le1$，积分两次 $\cosh''t=\cosh t\le\cosh 1$ 给 $\cosh t-1\le t^2\cosh 1/2$；同理，或用 $\sin(t/2)\le t/2$，有 $1-\cos t\le t^2/2$。又 $\sinh t\ge t$，故
$$
                      \frac{k}{N}\le\frac{1+\cosh 1}{2}\,t .
$$
这里没有把 $t$ 固定后再取体积极限，所以该不等式也适用于随 $N$ 缩小的区间。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解。** 取 $t_0>0$ 使给定估计在 $t\le t_0$ 成立。$t\ge t_0$ 的积分和 $K_s(\pi)$ 都为 $O(s)$。对 $t\le t_0$，用 $\sin t\le t$ 和 $\cosh s-\cos t\ge c_0(s^2+t^2)$ 得到上界为常数乘
$$
   \int_0^{t_0}\frac{s t^{2+\beta}}{(s^2+t^2)^2}\,dt
      \le s^\beta \int_0^\infty\frac{u^{2+\beta}}{(1+u^2)^2}\,du .
$$
由于 $\beta<1$，积分在无穷远可积；由于 $\beta>0$，它在原点也可积。并且 $s=O(s^\beta)$ 当 $s\downarrow0$。故只需幂律上界就能推出 $O(s^\beta)$，但不能得到非零的首项系数。

</div>

## 第三十三章

[返回第三十三章习题](33_zero_field_susceptibility_and_uniform_integrability.md#习题)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解。** 核积分就是 $K_{2h}(\theta_0)$，由 $\sinh(2h)/h\to2$ 和分母 $\cosh(2h)-\cos\theta_0\to1-\cos\theta_0>0$，斜率为 $2/(1-\cos\theta_0)$。当 $\theta_0=\pi$ 时，$K_{2h}(\pi)=\tanh h$ 且斜率为一。若 $\theta_0\downarrow0$，斜率为 $4/\theta_0^2+O(1)$，因为 $1-\cos\theta_0=\theta_0^2/2+O(\theta_0^4)$。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解。** 角密度为 $\alpha\theta^{\alpha-1}/\pi^\alpha$。由于 $W(\theta)=4\theta^{-2}+O(1)$ 当 $\theta\downarrow0$，其加权密度的主项是 $4\alpha\theta^{\alpha-3}/\pi^\alpha$，而余项 $O(\theta^{\alpha-1})$ 在零附近可积。故总积分有限当且仅当 $\alpha>2$。在 $\alpha=2$ 时，主项为 $(8/\pi^2)\theta^{-1}$，从 $\delta$ 积到固定正角度后再计入远处的有限贡献，得到 $(8/\pi^2)\log(1/\delta)+O(1)$。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解。** 三种情形的弱极限都为 $\delta_\pi$。然而
$$
   \int W\,d\nu_N
      =1+\epsilon_N[W(\theta_N)-1]
      =1+4\epsilon_N/\theta_N^2+O(\epsilon_N).
$$
所以极限分别为 $1$、$1+4L$、$+\infty$。在后两种情形，任一固定 $\delta>0$ 最终都涵盖原子 $\theta_N$，因而 (33.3) 不成立。第一种情形的加权质量趋零，尽管角距离也趋零。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解。** 因 $m_N^\ast/N\to0$，极限磁化仍是 $\tanh h$，在原点斜率为一。用 (33.5) 且固定 $t=\tanh J>0$，线性项除以 $N$ 后趋零，二次项渐近 $t^2 N^{2\gamma-1}$。故在 $\gamma<1/2,\gamma=1/2,\gamma>1/2$ 时，磁化率极限分别为 $1,1+t^2,+\infty$。对簇单独计算，令 $m=m_N^\ast$，总方差至少 $[1+(m-1)t]^2\ge m^2t^2$，所以簇内归一化的 $\int W\,d\nu_{\rm star}\ge mt^2$。最大 $W$ 至少等于平均，故有一个 $\sin(\theta/2)\le1/(t\sqrt m)$ 的零点。由 $\sin(\theta/2)\ge\theta/\pi$ 得 $\theta\le\pi/(t\sqrt m)$，包括这个上界大于 $\pi$ 的小簇情形。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解。** 将给定界代入 (33.4) 的中间式。第一项不超过 $C/[1+\log(\delta_0/\delta)]^{1+\eta}$，积分项除去常数至多
$$
  \int_0^\delta \frac{dt}{t[1+\log(\delta_0/t)]^{1+\eta}}
       =\frac{[1+\log(\delta_0/\delta)]^{-\eta}}{\eta}.
$$
最后一步令 $v=1+\log(\delta_0/t)$。两项都趋零，与 $N$ 无关，故 (33.3) 成立。若 $\eta=0$，变换后的积分为从固定下限到无穷的 $dv/v$，发散，此上界无法给出一致控制。这不表示任何符合较弱上界的测度都失败，只表示这个估计不足以保证成功。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1　解。** 若方格只穿 $x$ 接缝，按一条水平边、竖直边、另一水平边、竖直边依次走，符号为 $(-1)^{\varepsilon_x},1,(-1)^{\varepsilon_x},1$，乘积为一。只穿 $y$ 接缝时交换方向同理。若两个接缝皆穿，两条水平边各取 $(-1)^{\varepsilon_x}$，两条竖直边各取 $(-1)^{\varepsilon_y}$，乘积仍一。水平整行绕一圈只穿一次 $x$ 接缝，所以总乘积可为负，确切为 $(-1)^{\varepsilon_x}$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2　解。** 固定一个水平整行 $L_x$ 和一个竖直整列 $L_y$，它们都是偶图。将任意 $F$ 变为 $F\triangle (h_x L_x)\triangle(h_y L_y)$，其中系数为零表示不取该环，为一表示取；这个映射把零扇区送到 $h=(h_x,h_y)$ 扇区。重复一次回到原图，故是双射。总偶图数为 $2^{V+1}$，由四扇区等分得每个为 $2^{V-1}$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3　解。** 水平整行上所有 $\tau_e\sigma_u\sigma_v$ 的乘积为 $-1$，所以每行至少有一条不满足的边，总数至少 $N$。达到下界时，竖直边全满足，而它们没有扭曲，因此每一列的自旋随 $y$ 不变，各行的唯一不满足边也必须在同一水平位置。这个位置有 $M$ 种；每种指定所有水平边满足与否，只差根自旋的两种选法，且沿整行相乘的闭合要求已由唯一不满足边和唯一负号保证。故有 $2M$ 幅配置达到下界，$Z_{10}(K)\sim 2M e^{K(E-2N)}$。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4　解。** $h_x=1$ 保证每一条竖直切缝都穿过奇数条水平选边。共有 $M$ 条不同切缝，每条水平边只归一条，故至少选 $M$ 条边。取任意一整行的水平环即可达到。等号时不能再有竖直边；有偶度的每一行子图只能全取或全不取，否则在取与不取相接处会出现奇数度。总边数为 $M$ 因而只取一行，共 $N$ 种，首项是 $N x^M$。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5　解。** 令 $g_u=-1$ 当 $u$ 落在两条竖直切缝之间选定的整个条带内，外部取 $+1$。对于横跨条带边界的水平边，$g_u g_v=-1$；其余水平边和所有竖直边均为 $+1$。设新边符号 $\tau'_e=\tau_e g_u g_v$，则负号从旧切缝搬到新切缝，竖直方向的原符号保持。变换 $\sigma'_u=g_u\sigma_u$ 自反，且 $\tau'_e\sigma'_u\sigma'_v=\tau_e\sigma_u\sigma_v$ 逐边成立，所以是等权双射。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1　解。** 设 $q=\tanh K=e^{-2K^*}$，则
$$
 \tanh K^*=\frac{1-q}{1+q}=e^{-2K},\qquad
 \sinh(2K^*)=\frac{q^{-1}-q}{2}
            =\frac1{2\sinh K\cosh K}=\frac1{\sinh(2K)}.
$$
故换两次回到 $K$。正固定点必有 $\sinh(2K)=1$。反过来若正参数满足这式，$\sinh(2K^*)=1$ 且 $\sinh$ 严格递增，故固定点唯一并等于 $\frac12\operatorname{arsinh}(1)=\frac12\log(1+\sqrt2)$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2　解。** 当 $\varepsilon=(1,0)$ 时符号是 $(-1)^{\nu_y}$，依次为 $+,+,-,-$。令 $P(i,j)=(j,i)$，则
$$
 (H^2)_{\varepsilon,\eta}
  =\frac14\sum_{\nu\in\mathbb F_2^2}
      (-1)^{\nu\cdot P(\varepsilon+\eta)}.
$$
若 $\varepsilon=\eta$，四项都为一；否则 $P(\varepsilon+\eta)$ 的某个坐标为一，成对翻动 $\nu$ 的对应坐标使两项抵消。故和除以四后就是单位阵元素。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3　解。** 在自对偶点 $\sinh(2K)=1$，$\widehat Z=Z$ 且 $HZ=Z$。第一行给 $2 Z_{00}=Z_{00}+Z_{10}+Z_{01}+Z_{11}$，即 (35.3)。由于 $H^2=I$，本征值只能为 $\pm1$；痕迹是二，维数为四，所以正本征值的重数为三，负本征值的重数为一。固定点向量只需落在三维子空间，四行条件合起来恰有一条线性独立约束。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4　解。** 逐自旋配置翻 $N$ 条边的耦合符号，指数相对原指数最多减少 $2KN$，给下界。高温式中周期时所有偶图权非负，而水平反周期只改变某些项的符号，给上界。周期对偶行因而可写成
$$
 \frac{Z_{00}(K)}{(\sinh 2K)^V Z_{00}(K^*)}
 =\frac12\sum_{\nu}\frac{Z_\nu(K^*)}{Z_{00}(K^*)}\in[1/2,2].
$$
这里已有周期项的贡献一，其余为正且至多一。不需要确定每个比值的更细量级；整行取对数再除以 $V$ 即给 $\log 2/V$ 的误差界。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5　解。** 取 $q(K)=c+\tfrac12\log\sinh(2K)$，任意常数 $c$。正半轴上这函数解析，且 $\sinh(2K^*)=1/\sinh(2K)$ 正好使 $q(K)-q(K^*)=\log\sinh(2K)$。所以等式本身不强迫奇点。若实际 $p$ 在 $K_{\rm sd}$ 可微，对等式在该点求导。由 $K^*(K)=-\tfrac12\log\tanh K$，有 $(K^*)'=-1/\sinh(2K)$，固定点的值为 $-1$。故 $2p'(K_{\rm sd})=2\coth(2K_{\rm sd})=2\sqrt2$，即条件下 $p'(K_{\rm sd})=\sqrt2$。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

东转北转角为 $+\pi/2$，相位 $B=e^{i\pi/4}$，北转东为 $-\pi/2$，相位 $\bar B$。相邻东、北的主子式为 $XY-BY\,\bar B X=0$；东、西的转移被禁，所以二阶主子式为 $X\bar X=x^2$。如选东、北、西三列，除各列权重后得到
$$
 \begin{pmatrix}1&B&0\\ \bar B&1&B\\ 0&\bar B&1\end{pmatrix};
$$
行列式为 $1-2 B\bar B=-1$。其他三列沿环重排，仍是同一个形状。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

$A^2-(b+c)^2=(1+b^2)(1+c^2)-(b+c)^2=(1-bc)^2$。分母 $A+b+c>0$，所以 $A-b-c$ 是 (36.4) 所写的非负分式。两个量 $1-\cos\theta$、$1-\cos\phi$ 非负，且在基本角区间内只在各自零点为零。临界时 $m=0$，用 $1-\cos u\asymp u^2$，$|\log S|\le C+2|\log r|$ 于小圆内成立（$r=(\theta^2+\phi^2)^{1/2}$）；$\int_0^{r_0} r|\log r|\,dr$ 有限。圆外分母有正下界且有上界，不产生其他奇性。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

代 $K=0$，得 $S=\cosh2L-\sinh2L\cos\phi$，而 (36.5) 中的根号是 $1$，对数平均等于 $\log[(\cosh2L+1)/2]=2\log\cosh L$，故压强为 $\log(2\cosh L)$。独立线链的转移矩阵是
$$
 \begin{pmatrix}e^L&e^{-L}\\ e^{-L}&e^L\end{pmatrix},
$$
本征值为 $2\cosh L$、$2\sinh L$，前者更大；周期长度趋无穷时每格对数配分函数就是它的对数。$L=0$ 时两个方法都给 $\log2$。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

交换方向后的 $b'=1/c,\ c'=1/b,\ A'=A/(bc)$。因此
$$
 S'(\theta,\phi)=A'-b'\cos\theta-c'\cos\phi
                   =\frac{S(\theta,\phi)}{bc}.
$$
将 $\log S=\log S'+\log(bc)$ 代回归一平均便得到所需差。各向同性时 $bc=s^2$，退成差值 $\log s$；不应误以为有限环面的单个全周期配分函数就满足没有扇区修正的同一恒等式。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

临界时 $s=1$；把 $\phi$ 积掉得 $\frac12\log2+(2\pi)^{-1}\int_0^\pi\operatorname{arcosh}(2-\cos\theta)d\theta$。用 $\cosh(2\operatorname{arsinh} z)=1+2z^2$，积分变成 $4 F(1)$。$F'(t)$ 可由有界的被积导数求得；换 $v=\cos u$ 后积分为 $\arcsin(t/\sqrt{1+t^2})/t=\arctan(t)/t$。在 $t<1$ 展开 $\arctan(t)/t=\sum_{n\ge0}(-1)^n t^{2n}/(2n+1)$。每项在 $[0,1]$ 上的绝对积分是 $1/(2n+1)^2$，总和有限，可逐项积分得到 $F(1)=\mathcal G$。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

极坐标给两个未归一的圆内积分
$$
 \pi\log\frac{m+R_0^2}{m},
 \qquad
 \pi\left(\frac1m-\frac1{m+R_0^2}\right).
$$
原积分有 $\tfrac12(2\pi)^{-2}$，换到 $x,y$ 后再乘 $2/\sqrt{bc}$，所以两个领先系数分别为 $1/(4\pi\sqrt{bc})$ 与 $1/(4\pi\sqrt{bc})$。$I_{mm}$ 来自对倒数求导，要给第二个系数加负号。圆外及用真实 $q_{b,c}$ 替换 $r^2$ 的余项受引理中的界控制。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

这里只改变 $b$，故 $D_0=2c_0\cosh(2K_0)$，$\mu=D_0^2/[2(b_0+c_0)]=2c_0^2(1+b_0^2)/(b_0+c_0)=2c_0$，最后利用了 $b_0c_0=1$。所以对数系数为 $2c_0/\pi$。在各向同性临界点，一向固定与两向同调分别给 $2/\pi$ 和 $8/\pi$；两向同调令 $(bc)'$ 翻倍，而系数对这个导数是二次的。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

由 $s(K^*(K))s(K)=1$ 在 $K_c$ 上求导，得 $K^{*\,\prime}(K_c)=-1$。对 $p_\square(K)-p_\square(K^*(K))=\log s(K)$ 在固定点求一阶导，得到 $2p_\square'(K_c)=s'(K_c)/s(K_c)=2\sqrt2$。这里只需压强一阶可微，无需二阶；因此 $u_c=-Jp_\square'(K_c)=-\sqrt2 J$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

对 $\beta=1/(k_B T)$ 有 $K=\beta J$，故 $u=-\partial_\beta p_\square(\beta J)=-Jp_\square'(K)$。再对 $T$ 求导，$dK/dT=-K/T$，遂有 $C_V=JKp_\square''(K)/T=k_B K^2p_\square''(K)$。$K=K_c/(1+\varepsilon)$ 给 $\log(1/|K-K_c|)=\log(1/|\varepsilon|)+O(1)$，乘上 $K^2=K_c^2+O(\varepsilon)$ 不改领先阶。对数系数 $8K_c^2/\pi=(2/\pi)\log^2(1+\sqrt2)>0$，因此从两侧接近时是正发散。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

由 (36.4)，$m(t)=d^2t^4/[2(b_0+c_0)]+O(t^5)$。设领先系数为 $a>0$，解析性给 $m'=4at^3+O(t^4)$，$m''=12at^2+O(t^3)$。故 $I_m m''=O(t^2\log(1/|t|))$，$I_{mm}(m')^2=O(t^2)$，含 $m'$ 的其他混合项也趋零。只对 $b,c$ 求导的积分及一阶量由支配收敛趋向 $I(0,b,c)$ 的相应导数；因此 $P''(t)$ 有有限极限，就是平滑背景沿路径的二阶导。余项 $P(t)-\log2-I(0,b(t),c(t))=O(t^4\log(1/|t|))$，它不贡献二阶 Taylor 项。横穿时 $m''(0)>0$，乘上同一个对数才不消失；两条结论考察的是不同路径。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1　解。** $\tfrac12\log(1-\lambda z^{-1})=-\sum_{n\ge1}\lambda^n z^{-n}/(2n)$，而 $-\tfrac12\log(1-\lambda z)=\sum_{n\ge1}\lambda^n z^n/(2n)$。没有常数项，正负次系数分别是一正一负。$z\mapsto z^{-1}$ 交换所有下标 $n$ 与 $-n$，使 Toeplitz 矩阵转置，不改行列式；$V_nV_{-n}$ 也仅交换乘法顺序，不改 Szegő 常数。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2　解。** 各向同性时 $S=\sinh^2(2K)$，$S'(K)=4\sinh(2K)\cosh(2K)$，故 $S'(K_c)=4\sqrt2$。于是
$$
 1-S^{-2}=8\sqrt2\,(K-K_c)+O((K-K_c)^2),\qquad
 m_+=(8\sqrt2)^{1/8}(K-K_c)^{1/8}(1+O(K-K_c)).
$$
正相的远距相关先取 $N\to\infty$ 后得 $m_+^2$，因此其首项是 $(8\sqrt2)^{1/4}(K-K_c)^{1/4}$。这不是先固定 $K_c$ 再量空间衰减的指数，虽然后一章的对角空间指数在数值上也为 $1/4$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3　解。** $C_1=a_0(\lambda)$ 是 $(1-\lambda z^{-1})^{1/2}(1-\lambda z)^{-1/2}$ 的常数项。两因子的首三项分别为 $1-\lambda z^{-1}/2-\lambda^2 z^{-2}/8$ 和 $1+\lambda z/2+3\lambda^2z^2/8$，只将指标相反的项相乘，故
$$
  C_1=1-\frac{\lambda^2}{4}-\frac{3\lambda^4}{64}+O(\lambda^6).
$$
而远距相关 $(1-\lambda^2)^{1/4}=1-\lambda^2/4-3\lambda^4/32+O(\lambda^6)$。二者从四阶开始不同；不是有了相同二阶项就能将一个局部相关当成磁化平方。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4　解。** 全局变号使 $\mu^-$ 的单点磁化为 $-m_+$，但不改两点乘积；混合律的磁化因此为 $(2p-1)m_+$，而远距的原始两点相关仍为 $m_+^2$。连通量极限得
$$
 m_+^2-\bigl((2p-1)m_+\bigr)^2=4p(1-p)m_+^2 .
$$
在 $S>1$ 时 $m_+>0$，所以只在 $p=0$ 或 $p=1$ 消失。缺乏簇分解来自整体相标签的随机性。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5　解。** 如果先对有限截断置 $\lambda=1$，和为 $-\frac14\sum_{n=1}^M1/n=-\frac14\log M+O(1)$。强 Szegő 的本章版本需要解析对数，此处其环域消失且全和发散。形式截断显示了可能的对数标度，却不能令 $M=N$ 后当作证明，因为原行列式余项在靠近临界符号时没有这个保证。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1　解。** 对 $0<\theta<2\pi$，$1-e^{i\theta}$ 的实部非负、辐角为 $\theta/2-\pi/2$。另一因子为它的共轭，所以由 $\lambda<1$ 的支路取极限，因子之比的平方根为 $\exp[i(\pi/2-\theta/2)]$。乘 $e^{-ij\theta}$ 作平均，出现频率 $j+1/2$，其端点相位差是 $-1$，给 $a_j(1)=1/[\pi(j+1/2)]$。前三个所问值为 $2/\pi,2/(3\pi),-2/\pi$。实系数不表示 $a_{-j}=a_j$；转置整体虽不改行列式，矩阵本身却可以不对称。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2　解。** 行列式为
$$
 C_2^{\mathrm c}=\det\begin{pmatrix}2/\pi&-2/\pi\\2/(3\pi)&2/\pi\end{pmatrix}
       =\frac{16}{3\pi^2},\qquad r_1=\frac{8}{3\pi}.
$$
在乘积式取 $N=2$ 只有 $d=1$ 一对，附加因子 $(1-1/4)^{-1}=4/3$，所以同样得到 $(2/\pi)^2(4/3)$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3　解。** (39.3) 的每个尾乘积在 $(0,1)$，故 $C_{N+1}^{\mathrm c}=r_NC_N^{\mathrm c}<C_N^{\mathrm c}$。增加 $N$ 会从乘积中剔除一个小于一的因子，所以 $r_N>r_{N-1}$。 将 $C_{N+1}^{\mathrm c}/C_N^{\mathrm c}>C_N^{\mathrm c}/C_{N-1}^{\mathrm c}$ 交叉相乘就是所需不等式，即序列严格对数凸。这里「越来越慢」指每多走一格的相对损失 $1-r_N$ 变小，不取决于观测时怎样画坐标轴。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4　解。** 对给定的两个分式从 $d=N+1$ 起望远镜相加，得到
$$
 \sum_{d>N}\frac1{d^2}=\frac{1}{N+1/2}+O(N^{-3})
 =\frac1N-\frac1{2N^2}+O(N^{-3}) .
$$
由 $\log(1+1/N)=1/N-1/(2N^2)+O(N^{-3})$，推得
$\log r_N+\tfrac14\log(1+1/N)=O(N^{-3})$；这里 $\log(1-1/(4d^2))$ 的二阶尾项为 $O(N^{-3})$。将增量从 $N$ 加至无穷，归一化对数距极限为 $O(N^{-2})$，取指数便得同阶的相对余项。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5　解。** 由 (39.4)，将 $C_N^{\mathrm c}$ 换成 $\mathcal A N^{-1/4}$ 的总误差为 $O(\sum_{N=1}^\infty N^{-5/4})=O(1)$。积分比较给 $\sum_{N=1}^L N^{-1/4}=\tfrac43 L^{3/4}+O(1)$，所以所问量为
$$
        \frac{8\mathcal A}{3}L^{3/4}+O(1).
$$
它把 $2L+1$ 个共线位置纳入统计；二维磁化率还需要不同方向和整层格点的相关，还要区分临界有限截断与温度趋近临界时的无限网格求和。这条单线计算不包含那些量。

</div>
<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1　解。** 每个自由叶的腔比值是 $\lambda$。根被占据时只能所有叶空，给总权 $\lambda$；根空时独立求和给 $(1+\lambda)^q$。故原概率为 $\lambda/[(1+\lambda)^q+\lambda]$。固定一个叶为占据则根必空，概率零；固定一个叶为空时该叶的因子取一，概率变为 $\lambda/[(1+\lambda)^{q-1}+\lambda]$。固定空叶后它不给树的其余部分任何约束，也不给非恒定权重，所以关于剩余顶点的分布与删除该叶和连边相同。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2　解。** $f(x)=4/(1+x)^2$，故三个区间依次为 $[0,4]$、$[4/25,4]$、$[4/25,2500/841]$。第三步的下值来自前一步未动的上值 $4$，自己不动；上值才减小。唯一腔固定点 $r_c=1$，若只看有两条子枝的腔顶，概率为 $1/2$。完整树的中心有第三条枝，根的占据比值是 $4/(1+1)^3=1/2$，故概率是 $1/3$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3　解。** 当 $d=1$，(40.5) 是两个取值在 $(0,1)$ 的数的乘积再开平方，因此对每个内点严格小于一；有限正 $\lambda$ 时在两侧端点也趋零，所以全局内点最大值严格小于一。用变换坐标的收缩夹逼，$L=U$，边界不可能分成两个根密度。按第 2 节同样的有限核权重论证，在双向链上 Gibbs 测度对任意有限正活动度唯一。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4　解。** 若 $z_1<z_2$，积分估计 $|H(z_2)-H(z_1)|\le\int_{z_1}^{z_2}|H'(z)|dz<z_2-z_1$。严格号来自非零长度区间内总有一小段被连续的 $|H'|$ 压在 $1$ 以下。若两点交换，其像距必须还等于原距离，矛盾。反过来 $H(z)=-z$ 在 $[-1,1]$ 上确有固定点 $0$ 且导数 $-1$，却把每对 $\pm z$ 交换。局部一个导数值不能代替全区间的严格长度性质。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5　解。** 将边两侧的腔权重都除以各自空状态的配分函数，得到单点权重 $1,r$；硬核联接把 $(1,1)$ 的权重置零，留下 $1,r,r,0$，归一化分母为 $1+2r$。所以每端边缘占据率为 $r/(1+2r)$。用 $\lambda=r(1+r)^d$ 代入 (40.3)，得到 $p(r)=r/(1+r+r)$，吻合。

</div>

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1　解。** $f(1+z)=(1+z/2)^{-2}=1-z+3z^2/4-z^3/2+O(z^4)$。直接代回第二次，三次系数为 $-2(-1/2+(3/4)^2)=-1/8$。所以 $C_2=1/8$。中心 $p'(1)=-1/3$，两侧和为 $2/(\sqrt{n/8})$ 的首项，乘 $1/3$ 得 $4\sqrt2/(3\sqrt n)$。所求极限为 $4\sqrt2/3$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2　解。** 对趋零的 $z_j$，有 $z_{j+1}/z_j=1-cz_j^\alpha+o(z_j^\alpha)$. 在 $1$ 处把 $y^{-\alpha}$ 作一阶展开，得 $z_{j+1}^{-\alpha}-z_j^{-\alpha}=\alpha c+o(1)$。求和并除以 $j$，Cesàro 平均给 $z_j^{-\alpha}/j\to\alpha c$，即结论。如果还没证明 $z_j\to0$，就不能保证余项真的进入趋零区间。例如一个在零附近有给定展开、但在别处另有稳定固定点的映射，起点落在那个固定点上时完全不会趋零。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3　解。** $d=2$ 时 $a=1/u,\ b=u$，活动度为 $(1+u)^2/u=a+b+2$，而 $ab=1$。故 $b-a=\sqrt{(\lambda-2)^2-4}=\sqrt{\lambda(\lambda-4)}$，根密度差为 $\sqrt{\lambda(\lambda-4)}/(\lambda-1)$。写 $\lambda=4(1+\varepsilon)$，首项 $(4/3)\sqrt{\varepsilon}$，与 (41.4) 在 $d=2$ 一致。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4　解。** 设 $\sigma^2=\pi_1(1-\pi_1)$，半径 $\ell\ge1$ 的球面和是 $\sigma^2(d+1)d^{\ell-1}(-\theta)^\ell$。临界时为 $\sigma^2(d+1)(-1)^\ell/d$；加上根自己的方差，整球有符号和为 $\sigma^2[1+(d+1)\sum_{\ell=1}^N(-1)^\ell/d]$，即偶 $N$ 为 $\sigma^2$，奇 $N$ 为 $-\sigma^2/d$。绝对和值没有符号抵消，等于 $\sigma^2[1+N(d+1)/d]$。有符号和是根与球内总占据数的协方差，而非总占据数自身的方差，允许为负。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5　解。** $\lambda<\lambda_c$ 时 $r<r_c$，所以 $d\theta<1$。加绝对值的球面项得几何和 $\pi_1(1-\pi_1)[1+(d+1)\theta/(1-d\theta)]$。隐式式 $\lambda=r(1+r)^d$ 给 $d\theta/d(\log\lambda)=r/[(1+r)(1+(d+1)r)]$，在阈值是 $(d-1)/(2d^2)$。因此 $1-d\theta\sim (d-1)(1-\lambda/\lambda_c)/(2d)$。这个量是无固定外边界的唯一 Gibbs 分布中、一个根与不同顶点的相关绝对值求和；(41.2) 则比较距离固定的一整层外部限制对根条件概率的两个极端，两者相当于不同观测。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

若连通分量为 $V_1,V_2$，图 Laplace 的零空间由两个分量的常数向量张成，维数为 $2$。整体平均高度为零只消除其中一个方向，仍可在第一个分量上抬高常数、在第二个分量上降低另一常数以保持总和零，而能量不变。因此在这一剩余直线方向积分无穷，不能归一化。

自然的约束是分别要求 $\sum_{v\in V_i}x_v=0$（$i=1,2$）。这两个约束消除全部零方向，剩余 $n-2$ 个正本征模态。由与 (42.4) 同样的高斯积分、每模平均能量为 $1/(2\beta)$，得总平均能量 $(n-2)/(2\beta)$。如果某个分量只有孤立的单个顶点，这个约束使它的高度恒为零，对应正模态数也为零。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

完全图的每点度数为 $n-1$，非对角元为 $-1$，故 $L=nI-\mathbf1\mathbf1^{\mathsf T}$。在常数方向本征值为零，而 $\mathcal H_0$ 上本征值恒为 $n$，所以
$$
 L^+=\frac1n\left(I-\frac1n\mathbf1\mathbf1^{\mathsf T}\right).
$$
由 (42.3)，单点方差为 $(n-1)/(\beta n^2)$，不同点协方差为 $-1/(\beta n^2)$。因此任意两点差值方差为 $2(n-1)/(\beta n^2)+2/(\beta n^2)=2/(\beta n)$，有效电阻为 $R(u,v)=2/n$。较多的平行路径降低了差值的方差。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

将路径顶点记为 $1,\ldots,n$，锚定 $x_1=0$，取增量 $z_i=x_{i+1}-x_i$。坐标变换 $(x_2,\ldots,x_n)\mapsto(z_1,\ldots,z_{n-1})$ 是行列式为 $1$ 的三角线性变换。能量恰为 $\sum_i w_i z_i^2/2$，所以 Gibbs 密度在这些增量坐标下分解为独立项 $z_i\sim N(0,1/(\beta w_i))$。对 $u<v$，
$$
 x_v-x_u=\sum_{i=u}^{v-1}z_i,\qquad
 \operatorname{Var}(x_v-x_u)=\frac1\beta\sum_{i=u}^{v-1}w_i^{-1}.
$$
这正是唯一树路径上的各边电阻之和除以 $\beta$。由锚定与零均值规范保持高度差联合分布的结论，两种规范下此方差都相同。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

对任意目标点对 $u,v$，原图上的最小能量单位流 $j_*$ 可以直接扩展到新图：新边上的流设为零，旧边的流保持不变。这样各顶点的净流条件保持不变，而且目标值与旧图一样。新图的最优值至多为该可行方案，故有效电阻不增加，进而由 (42.5) 高度差方差也不增加。若只是将所有边权乘 $c>0$，则 $L$ 变为 $cL$，伪逆在 $\mathcal H_0$ 上变为 $c^{-1}L^+$ 并仍在常数方向取零，所以整个零均值协方差矩阵变为原来的 $1/c$。这也与单位流目标函数统一乘 $1/c$ 相符。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

由 (42.7)，任取 $z_u=0,z_v=1$，减去共同均值后能量不改变，高度差仍为 $1$，故 $\sum_e w_e(Bz)_e^2\ge1/R(u,v)$。设 $h=L^+b$，有 $h_v-h_u=R(u,v)>0$，取 $z=(h-h_u\mathbf1)/R(u,v)$，满足端点条件且恰达到下界，所以 $C=R^{-1}$。

若 $u,v$ 是一条单位边权路径长度为 $d$ 的两个端点，则按边从 $u$ 至 $v$ 的高度增量之和是 $1$。Cauchy–Schwarz 给 $\sum_{i=1}^d z_i^2\ge1/d$，等号恰在所有增量为 $1/d$。因此最小变化为沿路径线性增长，第 $j$ 点高度 $j/d$；无 $1/2$ 系数的最小目标能量为 $1/d$，按 (42.1) 的原能量计则为 $1/(2d)$。有效电阻是 $d$。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

直接求和
$$
 \sum_{j=0}^{N-1}j(N-j)
 =N\frac{N(N-1)}2-\frac{(N-1)N(2N-1)}6
 =\frac{N(N^2-1)}6.
$$
故 (43.3) 的一维方差等于 $[2\beta N^2]^{-1}$ 乘该和，即 $(N^2-1)/(12\beta N)$。当 $N=4$，Fourier 本征值为 $0,2,4,2$，所以 $v_1(4)=\frac1{4\beta}(1/2+1/4+1/2)=5/(16\beta)$，与公式 $(16-1)/(48\beta)$ 相同。常数模态在零均值规范中完全移除，不能再计入一个倒数零本征值。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

在中心整数波数代表上，由 (43.5) 的误差界，$1/\lambda(k)$ 与 $N^2/(4\pi^2|k|^2)$ 的误差至多一个统一常数 $C$，而非零波数总数小于 $N^2$，所以在 (43.3) 除以 $\beta N^2$ 后，误差至多为 $C/\beta$。只保留 $|k|\le cN$ 时，删去的剩余非零波数的 $|k|$ 至少 $cN$，故各 $|k|^{-2}\le(cN)^{-2}$，删去总和至多 $1/c^2$。这是不随 $N$ 增大的有界项。结合格点和的对数首项 $2\pi\log N$，两种求和都具有 $v_2$ 的首项 $(2\pi\beta)^{-1}\log N$。因此固定比例的高波数截止不能改变这一低波数决定的系数。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

周期图共有 $n=N^d$ 个顶点及 $dn$ 条无向最近邻边。按平移和坐标置换对称性，每条边上的平均高度差平方相同，记为 $D$。由 (42.1)，平均能量为 $dnD/2$；由 (42.4) 又为 $(n-1)/(2\beta)$。相等即得
$$
 D=\frac{n-1}{\beta d n}=\frac1{\beta d}(1-N^{-d}).
$$
当 $N=3,d=2$，此方差为 $(1-1/9)/(2\beta)=4/(9\beta)$。这个结论取决于图的边数和每条边的统计对称性，并不需要逐个求解 Fourier 模式。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

令 $D(\theta)=4\sum_{i=1}^2\sin^2(\theta_i/2)$。在固定的充分小圆盘 $|\theta|\le r_0$ 内，$D(\theta)=|\theta|^2+O(|\theta|^4)$，且 $D(\theta)\ge c|\theta|^2$。所以
$$
 \left|\frac1{D(\theta)+\eta^2}-\frac1{|\theta|^2+\eta^2}\right|
 \le C\frac{|\theta|^4}{(|\theta|^2+\eta^2)^2}\le C.
$$
将它在圆盘上积分仅产生统一有界误差；圆盘以外原积分也有界，因为 $D(\theta)$ 与零保持正距离。圆盘内比较核的积分为
$$
 2\pi\int_0^{r_0}\frac{r}{r^2+\eta^2}dr
 =\pi\log\frac{r_0^2+\eta^2}{\eta^2}
 =2\pi\log(1/\eta)+O(1).
$$
除以 $\beta(2\pi)^2$ 即得 $v_{2,\eta}(\infty)=(2\pi\beta)^{-1}\log(1/\eta)+O(1)$。这明确是先取格点数趋无穷，再令质量趋零的结果；同时改变两个参数需要另作比较。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

令 $d_z=|z|$，当 $N>|z|$，一条路径长 $d_z$、另一条长 $N-d_z$。由 (42.8)
$$
 \mathbb E[(X_{x+z}-X_x)^2]=\frac{d_z(N-d_z)}{\beta N}
 \longrightarrow\frac{|z|}{\beta}.
$$
而零均值规范下的单点方差是 $(N^2-1)/(12\beta N)\sim N/(12\beta)$，线性发散。固定差值可消去两点共同的慢尺度变化，因此在这个模型里两点高度本身可能存在很大的不确定性，但相对高度只受两点间有限距离的控制。在 Fourier 表达式 (43.7) 中，同一个区别表现为因子 $1-\cos(2\pi k z/N)$ 抵消低波数奇性。

</div>

## 第44章　将离散自旋换成一个大球面，平均场相变还会存在吗

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

球面测度关于原点对称，故 $m$ 均值为零。它与单位球面的第一坐标同分布，单位球面所有 $N$ 个坐标平方的均值相等且和恒为一，因此每个均值为 $1/N$，即 $\mathbb E m^2=1/N$。用 (44.2) 作 Beta 积分的结果亦相同。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

$K=2$ 时 $m_*=\sqrt{1-1/2}=1/\sqrt2$，两极大点 $\pm1/\sqrt2$。压力为 $(1-\log2)/2$。由零场等权混合极限及 $|m|^2\le1$，二阶矩趋于两个极大点平方的等权平均，即 $1/2$。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

$K<1$ 时 $p'=p''=0$。$K>1$ 时 $p'=(1-1/K)/2$，$p''=1/(2K^2)$。在 $K\downarrow1$ 时右侧一阶导数趋零，和左侧相同；二阶右极限为 $1/2$、左极限为零。压力在临界点可微且一阶导数连续，却不二次可微。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

$\Phi''=K-(1+m^2)/(1-m^2)^2$。当 $m=m_*=\sqrt{1-1/K}$ 时，代入 $1-m_*^2=1/K$ 得 $K-(2-1/K)K^2=-2K(K-1)$。$m=0$ 时则为 $K-1$。所以 $K=1$ 的极大点二阶导数为零，不能取一个严格负的二次项作为局部高斯指数；Taylor 首个非零偶次项是 $-m^4/4$。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

$K=1$ 时 (44.7) 化为 $h=m^3/(1-m^2)$。由推论 44.3，$m\to0$，故 $h/m^3\to1$，即 $m(1,h)\sim h^{1/3}$。若 $K<1$，则 $h=(1-K)m+O(m^3)$，所以 $m(K,h)\sim h/(1-K)$。临界点的响应不再具有有限的原点线性斜率。

</div>

## 第45章　平均场球面模型在临界点为何出现四次涨落而不是普通正态

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

由 (45.2)，$K=3/4$ 时 $\sqrt N m$ 方差极限为 $4$，零场易感量极限同为 $4$。若 $h_N=\eta/\sqrt N$，在证明 (45.2) 的变量 $y=\sqrt N m$ 下新增因子 $\exp(\eta y)$。归一化前密度逐点趋于 $\exp(-(1-K)y^2/2+\eta y)$，由原来的高斯支配乘 $\exp(|\eta||y|)$ 仍可积，因此同一支配收敛论证成立。完成平方给极限 $\mathcal N(\eta/(1-K),(1-K)^{-1})=\mathcal N(4\eta,4)$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

对 $p\ge0$，正半轴 $\int_0^\infty y^p\exp(-y^4/4)dy=4^{(p+1)/4}\Gamma((p+1)/4)/4$，以 $p=0$ 的积分归一化（偶对称使两端的因子二抵消）。故
$\mathbb E Y^2=2\Gamma(3/4)/\Gamma(1/4)$，
$\mathbb E Y^4=4\Gamma(5/4)/\Gamma(1/4)=1$。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

$\eta=0$ 时 Gibbs 律对 $m$ 反射对称，故 $\chi_N=N\mathbb E m^2$。令 $Y_N=N^{1/4}m$，则 $N^{-1/2}\chi_N=\mathbb E Y_N^2$。由定理 45.2 的矩收敛，极限为
$$
 \frac{\int_\mathbb R y^2 \exp(\lambda y^2/2-y^4/4)dy}
      {\int_\mathbb R \exp(\lambda y^2/2-y^4/4)dy}.
$$
两积分均有限且分母严格正。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

正分支中心为 $m_*=1/\sqrt2$，条件 $m>0$ 下的 $\sqrt N(m-m_*)$ 极限方差为 $1/(2\cdot2(2-1))=1/4$。零场无条件 $\mathbb E m=0$，且 $\mathbb E m^2\to m_*^2=1/2$，所以 $N^{-1}\chi_N\to1/2$。条件分支的方差描述以单个非零极大点为中心的局部波动；无条件两个分支之间的宏观差仍存在，所以整体方差不缩到同一个 $1/N$ 阶。这解释了两个结果的差异。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

在 $\eta$ 的任意固定有界邻域，四次负指数支配乘 $1,|y|,y^2$ 的指数函数，故可两次对 $\eta$ 作积分下求导。于是 $\partial_\eta A=\int y\exp(\cdots)dy$、$\partial_\eta^2 A=\int y^2\exp(\cdots)dy$。对数导数分别为 $\partial_\eta A/A=\mathbb E Y$ 和 $\partial_\eta^2 A/A-(\partial_\eta A/A)^2=\operatorname{Var}(Y)$。当 $\eta=0$，密度偶对称，均值零；该密度在整个实轴严格正，不集中在一点，方差严格正。

</div>

## 第46章　固定边界的高斯自由场，为什么能够把区域内部的涨落和外部条件分开

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

能量为 $\frac12[a(x-\eta_0)^2+b(\eta_2-x)^2]$，内部矩阵 $L_{DD}=a+b$。求导令零得到 $h_1=(a\eta_0+b\eta_2)/(a+b)$。由配方 $X_1\sim N(h_1,1/[\beta(a+b)])$。代入 $h_1-\eta_0=b(\eta_2-\eta_0)/(a+b)$、$\eta_2-h_1=a(\eta_2-\eta_0)/(a+b)$，最小能量 $\mathcal E(h)=ab(\eta_2-\eta_0)^2/[2(a+b)]$。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

由 (46.9)，$G_D(2,2)=2(4-2)/4=1$，故无条件方差 $1/\beta$。给定 $X_1,X_3$，内部只有 $X_2$，条边权一各连一个条件边界，均值为 $(X_1+X_3)/2$、方差 $1/(2\beta)$。条件方差严格下降，且其差由 (46.6) 中条件调和平均的方差承担。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

固定 $j$，左斜率（每增加一格的差值）为 $(n-j)/n$，右斜率为 $-j/n$。在 $i=j$ 负二阶差分等于左斜率减右斜率，即 $(n-j+j)/n=1$，其他内部格点斜率不变所以为零；边界又为零。故该列恰满足 $L_{DD}G_D(\cdot,j)=e_j$。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

由域 Markov 分解，$(\widetilde\Phi_U)_U=\Phi_U-A\Phi_W$，$A=-L_{UU}^{-1}L_{UW}$。令 $G=G_D$，从 $L_{DD}G=I$ 的 $(U,W)$ 块得 $L_{UU}G_{UW}+L_{UW}G_{WW}=0$，即 $G_{UW}=AG_{WW}$。所以 $\operatorname{Cov}(\Phi_U-A\Phi_W,\Phi_W)=\beta^{-1}(G_{UW}-AG_{WW})=0$。任意两线性观测交叉协方差因之为零。联合向量是原 Gaussian 向量的线性变换，仍为联合 Gaussian，因此不相关意味着独立。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

任意正定 $A$，配方 $2b^{\mathsf T}z-z^{\mathsf T}Az=b^{\mathsf T}A^{-1}b-(z-A^{-1}b)^{\mathsf T}A(z-A^{-1}b)$，最大值即第一项。取 $A=L_{DD}$，若把最大化的 $z$ 限制在 $W$ 均为零，所得子问题的最大值为 $b_U^{\mathsf T}L_{UU}^{-1}b_U$，因其二次型变成 $L_{UU}$。完整空间的最大值不少于限制空间的值，故 $b^{\mathsf T}G_D b\ge b^{\mathsf T}\overline G_U b$ 对全部 $b$，即半正定序 (46.7)。

</div>

## 第47章　随机游走的访问次数为什么就是 Green 核，消去隐藏顶点又怎样改变边界场

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

从内部点 $1$ 出发，下一步必到边界 $0$ 或 $2$，因此到边界前只访问一点一次（时刻零），$H_D(1,1)=1$。度 $d_1=2$，所以 $G_D(1,1)=1/2$，Gaussian 方差 $1/(2\beta)$，也可从 $L_{DD}=2$ 直接得到。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

从点 $1$ 一步必到边界，命中 $0$ 的概率 $a/(a+b)$、命中 $2$ 的概率 $b/(a+b)$。加权边界高度的期望为 $(a\eta_0+b\eta_2)/(a+b)$，与第46.1题配方得到的调和均值一致。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

$D=\{1,2\}$，每点度为二，所以 $P_D=\begin{pmatrix}0&1/2\\1/2&0\end{pmatrix}$。逆矩阵 $(I-P_D)^{-1}=\begin{pmatrix}4/3&2/3\\2/3&4/3\end{pmatrix}$。右乘度逆 $I/2$ 得 $G_D=\begin{pmatrix}2/3&1/3\\1/3&2/3\end{pmatrix}$，全部非负且对称，与 (46.9) 在 $n=3$ 时匹配。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

约化后两个端点有效权为 $ab/(a+b)$，固定端点 $3$ 为零，端点 $1$ 的方差为 $(a+b)/(\beta ab)$。原图固定点 $3$ 后的内部矩阵在顺序 $(1,2)$ 上为 $\begin{pmatrix}a&-a\\-a&a+b\end{pmatrix}$，行列式 $ab$，逆矩阵为 $\frac1{ab}\begin{pmatrix}a+b&a\\a&a\end{pmatrix}$，故观测端点方差为其左上元乘 $1/\beta$，与约化结果一致。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

块矩阵 $L_{DD}=\begin{pmatrix}L_{UU}&L_{UR}\\L_{RU}&L_{RR}\end{pmatrix}$ 左乘 $\begin{pmatrix}I&0\\-L_{RU}L_{UU}^{-1}&I\end{pmatrix}$，后者行列式为一，得到块上三角矩阵，对角块为 $L_{UU}$、$L_{RR}-L_{RU}L_{UU}^{-1}L_{UR}=S_{RR}$。乘积行列式即所求。原零边界归一化常数 $(2\pi/\beta)^{|D|/2}(\det L_{DD})^{-1/2}$，由 (47.6) 边际中消去内部的因子 $(2\pi/\beta)^{|U|/2}(\det L_{UU})^{-1/2}$；剩余归一化常数之商为 $(2\pi/\beta)^{|R|/2}(\det S_{RR})^{-1/2}$，正是保留 Gaussian 的积分常数。

</div>


## 第四十八章习题解答

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

每棵生成树正好删掉一条边，权重分别为 $ab,ac,bc$，故 $\tau=ab+ac+bc$。设边 $a$ 连接顶点 $1,2$，边 $b$ 连接 $2,3$，边 $c$ 连接 $1,3$，锚定顶点 $3$。则
$$
 \widehat L=\begin{pmatrix}a+c&-a\\-a&a+b\end{pmatrix},\qquad
 \det\widehat L=(a+c)(a+b)-a^2=ab+ac+bc.
$$
与组合计数一致。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

生成树必须恰取一条边，故 $\tau=\sum_iw_i$、$p_i=w_i/\sum_jw_j$。锚定一个顶点后仅剩一个高度变量，$\widehat L=[\sum_iw_i]$，Gaussian 方差为 $1/(\beta\sum_i w_i)$，边差平方期望也为此值。乘 $\beta w_i$ 就得到所求 $p_i$。有效电阻是 $1/\sum_iw_i$，因为平行边构成的约化二次型具有这一系数的倒数。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

约化矩阵为 $nI_{n-1}-\mathbf1_{n-1}\mathbf1_{n-1}^{\mathsf T}$。在常数向量上本征值是 $n-(n-1)=1$，在正交空间中本征值为 $n$、重数 $n-2$。因此 $\tau(K_n)=n^{n-2}$（$n=2$ 时也成立）。完全图的所有边对称，而任一树有 $n-1$ 条边，共 $n(n-1)/2$ 个等概率边，故 $p_e=(n-1)/(n(n-1)/2)=2/n$。这也由 (48.6) 得出。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

四边形的四棵树各删去一条边，等概率，因此指定边以概率 $p_e=3/4$ 被包含。改权 $\rho=3$ 后，由 (48.8) 得
$$
 p_e(3)=\frac{9/4}{1+2(3/4)}=\frac9{10},
 \qquad
 \frac{Z_{\rm G}(\beta,w_3)}{Z_{\rm G}(\beta,w)}
 =\big(1+2(3/4)\big)^{-1/2}=\sqrt{2/5}.
$$
也可直接检查改权后四树的权重变成三棵权重三和一棵权重一，总和十。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

每棵树恰有 $n-1$ 条边，所以新权重乘积全都同时乘 $\rho^{n-1}$，从而 $\tau_\rho/\tau=\rho^{n-1}$，归一化概率法完全不变。Gaussian 积分中 $\widehat L$ 变为 $\rho\widehat L$，作 $h'=\sqrt\rho\,h$，Jacobian 为 $\rho^{-(n-1)/2}$，所以 $Z_{{\rm G},\rho}/Z_{\rm G}=\rho^{-(n-1)/2}$，与 (48.3) 中行列式的比例一致。

</div>

## 第四十九章习题解答

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

设对角矩阵 $D$ 在反转边对应位置取 $-1$，其余取 $+1$。则 $A'=DA$，有 $(A')^{\mathsf T}A'=A^{\mathsf T}A$，所以 $K'=DKD$。于是 $K'_{SS}=D_S K_{SS} D_S$，行列式乘以 $(\det D_S)^2=1$；单边对角元保持不变，非对角元只乘以两个符号。故其平方不变，(49.4) 也与取向无关。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

三角形三棵树等概率，各包含两条边，故每条边概率 $2/3$；两指定边共同出现只可能恰为这两边的树，概率 $1/3$。协方差为 $1/3-4/9=-1/9$，所以 $K_{ef}^2=1/9$。压缩矩阵的两个对角元均为 $2/3$，非对角元绝对值 $1/3$，特征值即 $1,1/3$。因此 $N_S$ 与 $1+\operatorname{Bernoulli}(1/3)$ 同分布，$\Pr(N_S=1)=2/3,\Pr(N_S=2)=1/3$，与直接组合枚举一致。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

同时增加全部对数边权同一个量 $t$，所有树乘同一个因子 $e^{t(n-1)}$，所以其概率法及 $p_e$ 均不变。沿该方向求导给 $\sum_f\partial p_e/\partial\log w_f=0$。另一方面用 (49.6)，
$$
 \sum_f\frac{\partial p_e}{\partial\log w_f}
 =\operatorname{Cov}(I_e,\sum_f I_f)=\operatorname{Cov}(I_e,n-1)=0.
$$
两者是尺度对称性与固定配置基数的不同表述。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

四条边中随机均匀删去一条。删去指定的两条中的一条时 $N_S=1$，概率 $1/2$；删去另两条中的一条时 $N_S=2$，概率 $1/2$。故均值 $3/2$、方差 $1/4$。删去 $S$ 后剩余两条相邻边，组成一个三顶点分量和一个孤立点，所以 $c(E\setminus S)=2$，谱中参数一的重数为一。$S$ 本身同样构成三顶点分量和孤立点，$n-c(S)=2$，故两个参数均正、无零。由迹等于均值 $3/2$，余下参数为 $1/2$。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

每条桥属于每棵树，因此 $N_S=|S|$ 恒定、方差零。压缩 $K_{SS}$ 半正定且不超过 $I$，迹已经等于 $|S|$，所以其所有特征值都为一，即 $K_{SS}=I$。若 $S$ 是一棵树而原图还有另一条边 $f\notin S$，将 $f$ 加入树会形成一个圈（平行边也可以形成长度二圈）。移除圈中一条原树边即可得到不同生成树，其在 $S$ 中的边数小于 $|S|$，且该树概率严格正。若压缩谱所有参数等于一则 $N_S=|S|$ 恒等，矛盾，所以必有参数严格小于一。

</div>


## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

有两个单点分量的构形权 $q_1q_2$；选择边且以一号为根的权 $wq_1$，以二号为根的权 $wq_2$。所以 $Z=q_1q_2+w(q_1+q_2)$。矩阵
$$
 L+Q=\begin{pmatrix}w+q_1&-w\\-w&w+q_2\end{pmatrix}
$$
的行列式正是此值。不存在选边后同时选两个根的合法构形，因为那样同一分量有两个根。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

一号为根的总权为 $q_1q_2+wq_1$，二号为根为 $q_1q_2+wq_2$，边存在的总权为 $w(q_1+q_2)$。除以 $Z$ 得概率分别为 $q_1(q_2+w)/Z,\ q_2(q_1+w)/Z,\ w(q_1+q_2)/Z$。分子相加为 $2[q_1q_2+w(q_1+q_2)]=2Z$，故三概率之和为二，与每个构形的根数加边数恒为二一致。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

唯一森林没有任何边，每个顶点单独成分量且必须为根，所以 $Z=\prod_iq_i=\det Q$。$G_Q=Q^{-1}$，每个根概率 $q_i/q_i=1$，边概率没有可用边。终止核 $G_QQ=I$，游走从哪里开始就在哪里终止，期望时间为 $1/q_i$。这些式子不要求连通性；连通性是在 (50.6) 的单零谱及后续小质量单根极限中使用。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

由逆矩阵公式，
$$
 G_Q=\frac1Z\begin{pmatrix}w+q_2&w\\w&w+q_1\end{pmatrix}.
$$
从一开始最终在二终止概率为 $q_2(G_Q)_{12}=q_2w/Z$。总生存时间为两处期望占用时间之和，即 $(2w+q_2)/Z$。也可由初始一号位置的第一事件速率 $w+q_1$ 和二号位置的第一事件速率 $w+q_2$ 写出两个线性等待方程，解相同。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

给定无根森林，边权固定，各根选择恰含相同的 $q^k$ 因子，所以所有合法根选择等概率。一共有 $\prod_\ell s_\ell$ 种，各分量独立且在自己的顶点内均匀选择。对无根森林求边缘时，这个计数因子乘入了 $q^k\prod_e w_e$，它依赖分量大小而不仅依赖 $k$。例如分量大小 $(1,3)$ 和 $(2,2)$ 都有两个分量而根选择数分别是三和四，故原模型一般不是所述无根权重。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

$L+qI=\begin{pmatrix}q+w&-w\\-w&q+w\end{pmatrix}$，行列式 $q(q+2w)$，因此
$$
 K_{\mathcal R}=\frac1{q+2w}\begin{pmatrix}q+w&w\\w&q+w\end{pmatrix}.
$$
两点同时为根的概率是行列式 $q/(q+2w)$。直接枚举时总权 $q^2+2qw$，两根构形权 $q^2$，给相同比值。协方差是 $-w^2/(q+2w)^2$，从直接计算联合概率减去两个边缘 $(q+w)/(q+2w)$ 的乘积也得到相同值。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

完全图 $L=w(nI-\mathbf1\mathbf1^T)$，故常数向量特征值零，其正交补特征值 $nw$，重数 $n-1$。令 $\theta=q/(q+nw)$，得到
$$
 \mathbb E s^N=s(1-\theta+s\theta)^{n-1},
 \qquad N\overset{\rm law}=1+\operatorname{Binomial}(n-1,\theta).
$$
均值为 $1+(n-1)\theta$，方差 $(n-1)\theta(1-\theta)$。公式亦覆盖 $n=1$ 时 $N=1$ 的退化情况。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

由练习51.1协方差严格为负（因为 $w>0$），所以根指示变量不独立。另一方面两顶点的 Laplace 特征值为 $0,2w$，故根数的概率生成函数为 $s(2w/(q+2w)+sq/(q+2w))$，也就是一个确定等于一的变量加上一个成功概率 $q/(q+2w)$ 的独立 Bernoulli 变量。这个分布表示不指定哪一个实际顶点是确定的根；两点各自仍有概率不成为根。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

路径 Laplace 矩阵为
$$
 L=\begin{pmatrix}1&-1&0\\-1&2&-1\\0&-1&1\end{pmatrix}.
$$
向量 $(1,1,1)$、$(1,0,-1)$、$(1,-2,1)$ 分别对应 $0,1,3$。所以 $\sum_{\nu\ge2}\lambda_\nu^{-1}=1+1/3=4/3$。从 (51.9)、(51.10)，得到单根概率 $1-\frac43q+O(q^2)$、根数均值 $1+\frac43q+O(q^2)$、根数方差 $\frac43q+O(q^2)$。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

第一条边可取 $b=(1,-1,0)^T$，$Lb=(2,-3,1)^T$，故 $b^TLb=5$；第二条边由反射对称得到同值。各边出现概率均为 $2/q-5/q^2+O(q^{-3})$，和为 $4/q-10/q^2+O(q^{-3})$。另一方面 $\lambda_2=1,\lambda_3=3$，谱给
$$
 \mathbb E M=\frac1{q+1}+\frac3{q+3}
       =4/q-(1+9)/q^2+O(q^{-3}),
$$
两种计算一致。

</div>


## 第五十二章习题解答

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

由包含反演，二点集概率为 $1/6$。仅选点一的概率为 $1/2-1/6=1/3$，仅选点二的概率为 $1/3-1/6=1/6$，空集概率为 $1-1/2-1/3+1/6=1/3$。四项非负并恰好相加为一。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

这是秩一投影核，定理52.2 使随机集合大小恒为一，位置概率为 $|u_i|^2$。所以 $\mathbb P(X=\{1\})=\mathbb P(X=\{2\})=1/2$，第三点的单点集概率零，其他大小的集合也为零。任意两点包含概率由集合大小恒一立即为零；同时秩一矩阵的每个二阶主子式都为零，与 (52.2) 相符。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

选中谱指标一的 Bernoulli 概率为一，指标二为一半，指标三为零。对应谱向量是标准坐标向量，所以条件投影点集必恰等于被选的谱位置。由此 $X=\{1\}$ 和 $X=\{1,2\}$ 各以概率 $1/2$ 发生。总点数为 $1+\operatorname{Bernoulli}(1/2)$，期望 $3/2$、方差 $1/4$；也等于 $\operatorname{tr}K=3/2$、$\operatorname{tr}(K-K^2)=1/4$。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

$\det(I+L_0)=\det\begin{pmatrix}3&1\\1&3\end{pmatrix}=8$，主子式为一（空集）、二、二、三，因此四个概率依次是 $1/8,1/4,1/4,3/8$。核为

$$
 K=\begin{pmatrix}2&1\\1&2\end{pmatrix}
        \frac18\begin{pmatrix}3&-1\\-1&3\end{pmatrix}
   =\frac18\begin{pmatrix}5&1\\1&5\end{pmatrix}.
$$

$\det K=(25-1)/64=3/8$，恰是同时选两点的概率，与精确集合公式一致。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

秩二投影的 DPP 由定理52.2 每次恰选两个点，所以空集概率零。若存在有限半正定 $L_0$ 用 (52.8) 描述同一概率律，则空集概率按空行列式约定为 $1/\det(I+L_0)$，因 $L_0$ 有有限非负本征值，分母为正有限数，所以该概率严格正，矛盾。

</div>

## 第五十三章习题解答

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

边缘核为 $\operatorname{diag}(1/3,1/2)$（按点一、三排序）；补集核为 $I-K=\operatorname{diag}(2/3,1/3,1/2)$。给定点二出现时，块 $K_{R,\{2\}}$ 为零，所以 Schur 修正项为零，剩余条件核同样为 $\operatorname{diag}(1/3,1/2)$。这符合原核对角时各位置独立的情形。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

由 (53.1)，空集概率为 $\det(I-K)=(1/2)^2-(1/4)^2=3/16$。包含反演亦给

$$
 \mathbb P(X=\varnothing)
 =1-\mathbb P(1\in X)-\mathbb P(2\in X)
                   +\mathbb P(1,2\in X)
 =1-1/2-1/2+3/16=3/16,
$$

与补集公式一致。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

按 $R=(1,3),A=\{2\}$ 排列，$K_{RR}=(1/2)I_2$，$K_{RA}=(1/4,1/4)^{\mathsf T}$，$K_{AA}^{-1}=2$。由 (53.2)，

$$
 K^{+A}=\frac12 I_2-\frac18\begin{pmatrix}1&1\\1&1\end{pmatrix}
       =\begin{pmatrix}3/8&-1/8\\-1/8&3/8\end{pmatrix}.
$$

两点同时出现的条件概率为行列式 $(9-1)/64=1/8$。单点条件包含概率均为 $3/8$，比无条件的 $1/2$ 小。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

此时 $(I_A-K_{AA})^{-1}=2$，块修正大小相同但符号为正：

$$
 K^{-A}=\frac12 I_2+\frac18\begin{pmatrix}1&1\\1&1\end{pmatrix}
       =\begin{pmatrix}5/8&1/8\\1/8&5/8\end{pmatrix}.
$$

所以剩余两个点的单点条件包含概率均为 $5/8$，高于原边缘概率 $1/2$。也可核对其本征值为 $3/4,1/2$，确实仍是半正定收缩核。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

首先排除点一，事件概率为 $1-1/3=2/3$。由例53.5 的公式，剩余核在点二、三上为

$$
 K^{-\{1\}}=\frac{1}{2/3}
                      \begin{pmatrix}1/3&1/3\\1/3&1/3\end{pmatrix}
             =\begin{pmatrix}1/2&1/2\\1/2&1/2\end{pmatrix}.
$$

再条件包含点二，概率为 $1/2$，由 (53.2)，剩余点三的核为 $1/2-(1/2)^2/(1/2)=0$，即点集必为空。混合事件概率为 $(2/3)(1/2)=1/3$，也等于原秩一过程中唯一被选点是二的概率。

</div>


## 第五十四章习题解答

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

由 (54.2)，$G_K(z_1,z_2)=(2/3+z_1/3)(1/3+2z_2/3)$。设两变量都为 $z$，展开得 $2/9+(5/9)z+(2/9)z^2$，即点数概率 $(2/9,5/9,2/9)$。唯一内部对数凹不等式为 $(5/9)^2\ge(2/9)^2$，严格成立；边界外补零后的不等式也成立。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

该核是秩一投影，所以恰选一个点，两个位置的包含概率均为 $1/2$，故 $G_K(z_1,z_2)=(z_1+z_2)/2$。若两个变量虚部严格正，其和的虚部也正，从而多项式非零，直接得到实稳定性。点一计数为参数 $1/2$ 的 Bernoulli，方差 $1/4$；也可由 (54.8) 给跨区域元素平方 $|K_{12}|^2=1/4$。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

一个确定入选、一个确定排除，另两个 Bernoulli 参数分别 $1/2,1/4$。生成多项式

$$
 z\left(\frac12+\frac z2\right)
      \left(\frac34+\frac z4\right)
     =\frac38z+\frac12z^2+\frac18z^3 .
$$

故正概率点数为 $1,2,3$，对应 $3/8,1/2,1/8$，其他点数概率零。期望 $1+1/2+1/4=7/4$；方差 $1/4+(1/4)(3/4)=7/16$。其概率对数凹性可由 $(1/2)^2> (3/8)(1/8)$ 核查。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

跨块为零且全核 $K^2=K$，所以两个对角块分别满足 $K_{AA}^2=K_{AA}$、$K_{A^c A^c}^2=K_{A^c A^c}$，均为投影。由 (54.6) 两个点数的方差均为零，故确定值分别为 $\operatorname{tr}K_{AA}=\operatorname{rank}K_{AA}$、$\operatorname{rank}K_{A^c A^c}$。两个秩之和为全核秩 $r$，与总点数确定值相同。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

由 (54.7)，单点计数协方差为 $-|K_{12}|^2=-1/16$。两单点各自方差为 $1/4$，总点数方差为 $1/4+1/4+2(-1/16)=3/8$。本征值为 $3/4,1/4$，故由谱 Bernoulli 公式得 $(3/4)(1/4)+(1/4)(3/4)=3/8$，两种计算一致。

</div>

## 第五十五章习题解答

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

所有矩阵均为对角矩阵，对每个原参数 $\theta_i$ 和位置权 $d_i$，(55.4) 给新参数 $d_i\theta_i/(1-\theta_i+d_i\theta_i)$。因此第一点为 $(2/3)/(2/3+2/3)=1/2$，第二点为 $2/(1/3+2)=6/7$，新核 $\operatorname{diag}(1/2,6/7)$。从独立 Bernoulli 分布直接加权时，出现事件的概率权乘 $d_i$、未出现权不变，再归一化就得到同一公式，且独立性保留。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

原过程唯一入选点 $i$ 的概率为 $|u_i|^2$，由外场定义，新概率

$$
 \mathbb P_d(X_d=\{i\})=\frac{d_i|u_i|^2}{\sum_j d_j|u_j|^2}.
$$

令 $v=D^{1/2}u/\sqrt{u^*Du}$，分母严格正且 $\|v\|=1$。那么 $vv^*$ 是秩一投影核，其单点概率正好 $|v_i|^2$ 等于上述新概率，并且总点数确定为一，故给相同外场概率律。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

统一外场使零、一谱模式保持不变；原 $1/2$ 变为 $(3/2)/(1/2+3/2)=3/4$。因此新谱 $(1,3/4,0)$，期望 $7/4$，方差 $(3/4)(1/4)=3/16$。原确定入选模式数 $d=1$，严格分数模式数 $r=1$，所以有限统一外场可匹配的平均点数恰为开区间 $(1,2)$。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

二元素子集权为各自两个对角本征值乘积，分别 $\{1,2\}$ 权二、$\{1,3\}$ 权三、$\{2,3\}$ 权六。归一化常数 $e_2(1,2,3)=2+3+6=11$。因此条件概率依次为 $2/11,3/11,6/11$，其他子集条件概率零。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

每个单元素子集在原独立过程下的概率相同，条件唯一入选后概率均为 $1/5$。取 $u=\mathbf1/\sqrt5$，核 $uu^*=\mathbf1\mathbf1^{\mathsf T}/5$ 是秩一投影，其单点包含概率均为 $1/5$，且恰选一个点，所以给普通 DPP 表示。命题55.2 则讨论固定二点的均匀条件律并证明其不存在普通核；两者条件不同，只说明固定点数条件化有时仍为普通 DPP、有时不为，并无矛盾。

</div>


## 第五十六章习题解答

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

秩 $r=1$，第一次选择概率即 $K_{ii}$，所以分别为 $1/6,1/6,4/6$。它们均非负且和为一，等于剩余秩 $1$（此时没有已选点）。选择后秩降到零，过程结束。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

第一次在指标一、二间各以 $1/2$ 概率选择，第三个指标概率零。若第一点为一，则剩余投影在二点方向上为一，第二步必选二；反之类似。因此有序概率均为 $1/2$，无序集合 $\{1,2\}$ 概率为一。第三点在投影核初始对角已为零，此后降秩不会增加权重。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

初始秩为二、三个对角元均为 $2/3$，所以首步各概率 $1/3$。选择一点后，按 (56.7)，剩余主矩阵为
$$
 \begin{pmatrix}2/3&-1/3\\-1/3&2/3\end{pmatrix}
 -\frac1{2/3}
 \begin{pmatrix}-1/3\\-1/3\end{pmatrix}
 \begin{pmatrix}-1/3&-1/3\end{pmatrix}
 =
 \begin{pmatrix}1/2&-1/2\\-1/2&1/2\end{pmatrix}.
$$
它是秩一投影；余下第二点、第三点被选为下一项的概率各 $1/2$。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

指定有序前两项为 $i,j$ 时，(56.5) 给
$$
 \frac{K_{ii}K_{jj}-|K_{ij}|^2}{r(r-1)}.
$$
不指定顺序而要求前两项的集合为 $\{i,j\}$，包含两个互斥排列，所以概率是上述两倍。这与最终集合包含 $\{i,j\}$ 的概率 $\det K_{\{i,j\},\{i,j\}}$ 不同，后者还容许它们出现在其他顺序位置。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

由于 $Q_A$ 正交于已选向量张成空间，假设给 $Q_Av_i=0$，从而 $d_i(A)=0$。下一步概率为零，不能以正概率选择。由 (56.6)，新增集合 Gram 行列式为 $\det K_{AA}\cdot0=0$，符合线性相关性。

</div>

## 第五十七章习题解答

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

$e_1=6$，每个谱集合只含一个指标。由 (57.2)，概率为 $(0,1/6,2/6,3/6)$；也是全部 $\theta_i$，总和一，恰等于固定大小 $k=1$。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

$e_2=11$，所以 $\theta_1=1(2+3)/11=5/11$、$\theta_2=2(1+3)/11=8/11$、$\theta_3=3(1+2)/11=9/11$。共同包含 $\theta_{12}=1\cdot2/11=2/11$，协方差为 $2/11-(5/11)(8/11)=-18/121$，严格负。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

$k=1$ 故谱边缘为 $\theta_1=1/4,\theta_2=3/4$。所有四个酉矩阵元素的模平方为 $1/2$，由 (57.5)，每个原坐标点概率为 $(1/2)(1/4+3/4)=1/2$，与总共选一个点相符。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

固定大小律在十个二元素集合上均匀，故任意两点共同出现概率为 $1/10$。谱边缘均 $2/5$，自然平均核为 $(2/5)I_5$，任意二阶主子式为 $(2/5)^2=4/25$，两者差为 $4/25-1/10=3/50$。原因是混合中的主子式是非线性函数，不能把投影矩阵的期望直接代入其主子式。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

若 $L$ 秩为 $k$，恰有 $k$ 个严格正本征值，其他为零。式 (57.2) 中任何正权谱集合不能含零本征值，且大小必须为 $k$，所以唯一正权谱集合是全部正本征值指标，权重一。由定理57.1，原坐标集合律就是到 $L$ 的像空间的正交投影行列式律，具有该单一投影包含核。

</div>
