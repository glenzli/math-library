# 第六十二章　二次域的判别式与原始 L 因子：从整数环到逐素数分裂

上一章借助圆分特征标得到无平方因子整数 $d$ 对应的二次域的最小圆分导子。这个导子为什么恰等于域判别式的绝对值？怎样在不先进入一般类域论的情况下，根据判别式识别每个素数的分解类型？本章先从迹、范数的整数性直接求出二次域整数环，再将其模素数的商环与原始二次特征标的取值一一匹配。最终得到与圆分域分解平行但更精简的公式：二次域的 Dedekind zeta 恰等于 Riemann zeta 与一个原始二次 L 函数的乘积。

## 62.1 二次整数环的两种整基

取非一无平方因子整数 $d$，令 $K=\mathbb Q(\sqrt d)$。这里 $d$ 可以是正数或负数；“无平方因子”意味着不被任何素数的平方整除，特别 $d\ne0$。对于 $x=a+b\sqrt d$（$a,b\in\mathbb Q$），有
$$
 \operatorname{Tr}(x)=2a,\qquad
 \operatorname{Norm}(x)=a^2-db^2.
$$
若 $x$ 是代数整数，则其迹和范数都是有理代数整数，故为整数；反之若这两个量均为整数，则 $x$ 满足首一整数多项式
$$
 T^2-2aT+(a^2-db^2),
$$
故整于 $\mathbb Z$。于是这两个算术条件是充要的。

由 $2a\in\mathbb Z$ 与 $a^2-db^2\in\mathbb Z$，知
$$
 d(2b)^2=(2a)^2-4(a^2-db^2)\in\mathbb Z.
$$
若 $2b=u/v$ 为最简分数（$v\ge1$），则 $v^2\mid du^2$，且 $\gcd(u,v)=1$，因此 $v^2\mid d$。由于 $d$ 无平方因子，$v=1$，所以 $2b$ 也是整数。故任何代数整数都可写成
$$
 x=\frac{c+k\sqrt d}{2},\quad c,k\in\mathbb Z,\qquad
 c^2-dk^2\equiv0\pmod4,
 \tag{62.1}
$$
而这个条件也充分。

若 $k$ 为偶数，同余要求 $c$ 为偶数，故 $x\in\mathbb Z[\sqrt d]$。若 $k$ 为奇数，则要求 $c^2\equiv d\pmod4$。无平方因子的 $d$ 不可能模四为零，整数平方模四只有零、一两个值，所以后者发生当且仅当 $d\equiv1\pmod4$ 且 $c$ 为奇数。

因此
$$
 \boxed{
 \mathcal O_K=
 \begin{cases}
 \mathbb Z[\omega],\quad\omega=(1+\sqrt d)/2,&d\equiv1\pmod4,\\
 \mathbb Z[\sqrt d],&d\not\equiv1\pmod4.
 \end{cases}}
 \tag{62.2}
$$
确实在第一种情形中，$c,k$ 同奇偶，$x=(c-k)/2+k\omega$，反向任意这种整系数组合也符合 (62.1)。在第二种情形，$c,k$ 只能全为偶数，就得到标准整数多项式环。

## 62.2 判别式恰等于带符号的圆分导子

对于任一二次域基 $1,\theta$，令 $\theta'$ 为其共轭，则嵌入值矩阵
$$
 V=\begin{pmatrix}1&\theta\\1&\theta'\end{pmatrix}
$$
的行列式平方为 $(\theta-\theta')^2$，恰是该基的判别式（由迹矩阵为 $V^\mathsf TV$）。当基是 (62.2) 的整基时，这便是域判别式：
$$
 \boxed{\operatorname{disc}K=D=
 \begin{cases}
 d,&d\equiv1\pmod4,\\
 4d,&d\not\equiv1\pmod4 .
 \end{cases}}
 \tag{62.3}
$$
对于负数 $d$ 判别式亦为负，这与复嵌入的符号相符。

上一章已通过 Gauss 和构造证明，二次域包含于 $K_n$ 当且仅当 $|D|\mid n$，且对应的非平凡二次特征标的原始导子恰是 $|D|$。现在独立的整基计算表明，这个 $D$ 正好是实际域判别式。因此在次数二的情形，不仅导子和判别式的素因子集合吻合，其绝对大小也完全相等。下面将给出逐素数局部算术解释。

## 62.3 奇素数的分解与素数二的特殊形状

将上述整数环写为 $\mathbb Z[\theta]$，则 $\theta$ 满足首一最小多项式
$$
 f(T)=
 \begin{cases}
 T^2-T+(1-d)/4,&d\equiv1\pmod4,\\
 T^2-d,&d\not\equiv1\pmod4.
 \end{cases}
$$
其判别式恰为 $D$。有
$$
 \mathcal O_K/p\mathcal O_K\simeq
 \mathbb F_p[T]/(\overline f(T)).
 \tag{62.4}
$$
对于任意奇素数 $p$，若写 $f(T)=T^2+bT+c$，则 $4f(T)=(2T+b)^2-D$。因为二在 $\mathbb F_p$ 中可逆，$\overline f$ 的根数正好是平方方程 $y^2=D$ 在 $\mathbb F_p$ 中的解数。

- 若 $p\nmid D$ 且 $D$ 为模 $p$ 的非零平方，则有两个不同的线性因子，$p$ 分裂成两个不同素理想，各剩余域为 $\mathbb F_p$。
- 若 $D$ 为模 $p$ 的非平方，则 $\overline f$ 不可约，$p$ 保持为一个素理想，其剩余域为 $\mathbb F_{p^2}$。
- 若 $p\mid D$，则 $\overline f=(T-a)^2$，只有唯一极大理想 $\mathfrak P=(p,\theta-\widetilde a)$ 位于 $p$ 上方，剩余域为 $\mathbb F_p$，且 $p\mathcal O_K=\mathfrak P^2$，为分歧情形。

前两条由 (62.4) 和多项式中国剩余定理得到，正如在圆分域中所做的推导。第三条中，模 $p$ 的商环的唯一极大理想由 $T-a$ 生成，且其平方为零，因此 $\mathfrak P^2\subseteq p\mathcal O_K$；两者范数均为 $p^2$（素理想范数为 $p$，利用理想范数可乘，且整个整数环的整数基秩为二）。两个有限指数理想有包含关系且指数相同，必相等。

当 $p=2$ 时必须单独看。若 $D$ 为奇数，则 $d=D\equiv1\pmod4$，所以使用 $f(T)=T^2-T+(1-D)/4$。有两种情况：
$$
 \begin{cases}
 D\equiv1\pmod8:\ \overline f(T)=T^2+T=T(T+1),\\
 D\equiv5\pmod8:\ \overline f(T)=T^2+T+1.
 \end{cases}
$$
第一种在 $\mathbb F_2$ 中有两个不同根，二完全分裂；第二种在零、一处均非零，二保持为素理想。若 $D$ 为偶数，则 $d\not\equiv1\pmod4$，采用 $f(T)=T^2-d$。在特征二中，该多项式若 $d$ 为偶数就是 $T^2$，若 $d$ 为奇数就是 $(T+1)^2$。因此二发生分歧（理由与上述重复线性因子的情形完全相同）。

这就说明：二次域中发生分歧的有理素数恰是判别式的素因子，并具体给出了所有其余素数的分裂类型。

## 62.4 Kronecker 符号与原始二次特征标

定义素数处的符号
$$
 \eta_D(p)=
 \begin{cases}
 (D/p),&p\text{ 为奇素数},\\
 0,&p=2,\ D\text{ 为偶数},\\
 1,&p=2,\ D\equiv1\pmod8,\\
 -1,&p=2,\ D\equiv5\pmod8 .
 \end{cases}
 \tag{62.5}
$$
其中 $(D/p)$ 是 Legendre 符号（若 $p\mid D$ 则取零）。再对正整数按素因子完全乘性延伸，这就是基本判别式 $D$ 对应的 Kronecker 符号 $(D/a)$ 在正整数上的形式。

上一章构造了导子恰为 $|D|$ 的原始二次特征标 $\chi$。我们现在不必另外引用完整的 Kronecker 符号互反律，而可以直接证明 $\chi(p)=\eta_D(p)$ 对每个素数成立。

当 $p\mid D$ 时，原始导子含 $p$，按整数特征标定义 $\chi(p)=0=\eta_D(p)$。以下只处理 $p\nmid D$。令 $N=|D|$；因为 $K\subseteq K_N$，可以取圆分域整数环中位于 $p$ 上方的一个素理想 $\mathfrak P$。根据第五十七章的 Frobenius 同余公式，
$$
 \sigma_p(x)\equiv x^p\pmod{\mathfrak P}\qquad(x\in\mathcal O_{K_N}).
 \tag{62.6}
$$
在 $K$ 上，这个圆分自同构恰按 $\chi(p)$ 决定是否变号，即 $\sigma_p(\sqrt d)=\chi(p)\sqrt d$。

当 $p$ 为奇素数且 $p\nmid D$ 时，必有 $p\nmid d$，所以 $\sqrt d$ 模 $\mathfrak P$ 的像非零，因其平方为非零余类 $d$。将 $x=\sqrt d$ 代入 (62.6) 并在剩余域中除以该非零像，得到
$$
 \chi(p)\equiv d^{(p-1)/2}\pmod{\mathfrak P}.
$$
由 Euler 判据，右边为 $(d/p)$ 的余类，且正负一在奇特征中仍为不同元素。因 $D/d$ 为一或四，$4$ 为非零平方，故 $(d/p)=(D/p)$。于是准确得到 $\chi(p)=(D/p)$。

当 $p=2\nmid D$ 时不能以正负号直接消去，因为正负一模二相等。改用整数生成元 $\omega=(1+\sqrt d)/2$。若 $\chi(2)=1$，则 $\sigma_2(\omega)=\omega$，从 (62.6) 得剩余域中的像 $\bar\omega$ 满足 $\bar\omega^2=\bar\omega$；它只能是一或零。若 $\chi(2)=-1$，则 $\sigma_2(\omega)=1-\omega$，从同余得 $\bar\omega^2=1+\bar\omega$，所以 $\bar\omega$ 满足 $T^2+T+1$ 且不在 $\mathbb F_2$ 中。与此同时 $\bar\omega$ 必满足原整数生成元的最小多项式模二，而这两类方程的根集合没有交点（相减得一非零）。由 62.3 的模二分类可知
$$
 \chi(2)=
 \begin{cases}
 1,&D\equiv1\pmod8,\\
 -1,&D\equiv5\pmod8 .
 \end{cases}
$$
所以对所有素数均有 $\chi(p)=\eta_D(p)$。两函数完全乘性，故正整数上也处处一致。这就证明了基本判别式的 Kronecker 符号给出一个原始 Dirichlet 特征标，并且其导子为 $|D|$，而不是仅仅在与 $D$ 互素的少数整数上符号吻合。

## 62.5 二次 Dedekind zeta 的完整 Euler 因子

记 $\chi_D$ 为上述原始特征标。按照[第六十章](60_cyclotomic_dedekind_zeta_dirichlet_l_factorization.md)的理想范数与 Euler 积论证，$\operatorname{Re}s>1$ 时可将 $\zeta_K(s)$ 按有理素数拆分。

令 $X=p^{-s}$，考虑三类情形：
$$
 \begin{array}{c|c|c}
 \chi_D(p)&p\text{ 的分解类型}&\zeta_K(s)\text{ 的局部因子}\\\hline
 1&\text{两个不同素理想，各剩余次数一}&(1-X)^{-2}\\
 -1&\text{一个素理想，剩余次数二}&(1-X^2)^{-1}\\
 0&\text{一个素理想，分歧指数二}&(1-X)^{-1}
 \end{array}
$$
三种因子都可统一写成
$$
 [(1-X)(1-\chi_D(p)X)]^{-1}.
$$
逐素数取积，并利用绝对收敛，就得到
$$
 \boxed{\zeta_{\mathbb Q(\sqrt d)}(s)
       =\zeta(s)L(s,\chi_D),\qquad \operatorname{Re}s>1.}
 \tag{62.7}
$$
这是二次数域中“导子—判别式—分裂—L 因子”之间的一条完整链：整基给出判别式 $D$，Gauss 和确定原始特征标导子 $|D|$，有限域因子分解确定素理想，Frobenius 同余使后者与特征标的素数取值完全匹配。

例如 $K=\mathbb Q(\sqrt5)$ 有 $D=5$，其整数生成元满足 $T^2-T-1=0$。素数二因 $D\equiv5\pmod8$ 保持为素理想，素数五完全分歧，而十一处五是非零平方（$4^2\equiv5\pmod{11}$），所以十一分裂。于是对应 Euler 因子分别为 $(1-2^{-2s})^{-1}$、$(1-5^{-s})^{-1}$、$(1-11^{-s})^{-2}$。若改成 $K=\mathbb Q(\sqrt{-5})$，则因为 $-5\not\equiv1\pmod4$，判别式为负二十，连素数二也发生分歧；符号不能在计算导子时随意抹去。

## 习题

<div data-mb-exercise="ch62-ex01">

求 $K=\mathbb Q(\sqrt{17})$ 的一组整基、判别式、原始二次特征标导子，并判断素数二的分解类型。

</div>

<div data-mb-exercise="ch62-ex02">

对 $K=\mathbb Q(\sqrt{-6})$，写出整基与判别式，并分别判断素数二、三、五、七的分解类型。

</div>

<div data-mb-exercise="ch62-ex03">

求 $K=\mathbb Q(\sqrt{13})$ 中素数二、三、十三处的 $\chi_D(p)$ 取值，以及对应 Dedekind zeta 局部 Euler 因子。

</div>

<div data-mb-exercise="ch62-ex04">

说明在二不整除 $D$ 的情况下，为什么不能从 $\sigma_2(\sqrt d)\equiv(\sqrt d)^2$ 直接识别特征标正负号；使用整数生成元 $\omega$ 解释两个符号如何给出不同的最小多项式模二。

</div>

<div data-mb-exercise="ch62-ex05">

设 $K=\mathbb Q(\sqrt{-3})$，确定原始二次特征标的导子与正整数上的取值规则，写出 $\zeta_K(s)$ 的 L 函数分解，并计算素数二、三、七处的 Euler 因子。

</div>
