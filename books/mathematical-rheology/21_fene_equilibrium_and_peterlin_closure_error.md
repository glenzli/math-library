# 第二十一章　有限伸长的真平均，为什么不能只把平均放入分母

当分子链快拉到头，弹力不再与长度成线性比例。许多链中只有少数很长时，那小部分也可能承担很大的应力；简单用平均伸长代替所有伸长，会漏掉这段尾部。FENE-P 正是把这个难处理的平均换成一个易算的构象函数。本章用无流平衡的一个可积例子把误差算到分数，再用各向异性的两种连接向量说明：总应力的迹有比较方向，整个应力张量却未必按同一个方向错。

## 21.1　从线性弹簧改到有限伸长

沿用上一章的连接向量 $R$，取微观伸长平方上界 $b>0$，定义能量与回弹系数
$$
 U(R)=-\frac b2\log(1-|R|^2/b),\quad |R|^2<b,\qquad
 \nabla U(R)=\frac{R}{1-|R|^2/b}.
\tag{21.1}
$$
把 (20.1) 的线性回弹 $-R/(2\tau)$ 换为 $-\nabla U(R)/(2\tau)$。在给定适当矩与边界条件、可合法对 Itô 公式取期望时，构象矩形式为
$$
 \dot A=LA+AL^{\mathsf T}-\tau^{-1}\big(T-I\big),\qquad
 A=\mathbb E(RR^{\mathsf T}),\quad
 T=\mathbb E\frac{RR^{\mathsf T}}{1-|R|^2/b}.
\tag{21.2}
$$
两个回弹交叉项合成 $-T/\tau$，布朗二次变差仍给 $I/\tau$。与 Hookean 例不同，$T$ 不能一般由 $A$ 确定。这里考察给定平衡密度和有限期矩关系，不证明任意参数下奇异随机微分方程的边界可达性或空间耦合模型的解。

无流时，考虑球内归一化密度 $\rho(R)\propto e^{-U(R)}=(1-|R|^2/b)^{b/2}$。它的概率流在球内恒零：漂移和扩散的组合正比于 $-\rho\nabla U-\nabla\rho=0$。所以这是自然的无通量平衡密度。下面的积分直接基于此密度，不以未证明的到达平衡为前提。

## 21.2　精确平衡里的伸长与回弹，不是同一个平均

**定理 21.1（微观 FENE 平衡的精确二阶矩）。** 在上述 $d$ 维平衡密度下，$S=|R|^2/b$ 服从参数 $a=d/2,\ c=b/2+1$ 的 Beta 分布，且
$$
 A_{\mathrm{eq}}=\frac{b}{b+d+2}I,\qquad
 T_{\mathrm{eq}}=I.
\tag{21.3}
$$

**证明。** 球坐标的径向密度因子是 $r^{d-1}(1-r^2/b)^{b/2}$；取 $s=r^2/b$，变量替换给常数倍 $s^{d/2-1}(1-s)^{b/2}$，即 $\operatorname{Beta}(a,c)$。Beta 积分给 $\mathbb E S=a/(a+c)$，并且 $c>1$，故
$$
 \mathbb E\frac{S}{1-S}
   =\frac{\mathrm B(a+1,c-1)}{\mathrm B(a,c)}
   =\frac a{c-1} .
$$
这两个比值可由 Beta 递推或分部积分取得。球对称下 $\mathbb E[RR^{\mathsf T}h(|R|)]=\frac1d\mathbb E[|R|^2h(|R|)]I$：翻转坐标消掉非对角元，坐标置换令对角元相同，取迹即可。依次取 $h=1$ 与 $h=(1-|R|^2/b)^{-1}$，代得 (21.3)。第二个平均有限，即使回弹因子趋近球面时发散。

一种未校准的 Peterlin 代换是
$$
 T_{\mathrm P}(A)=\frac{A}{1-\operatorname{tr}A/b}.
\tag{21.4}
$$
若将真实 $A_{\mathrm{eq}}$ 代进去，得到 $T_{\mathrm P}(A_{\mathrm{eq}})=\frac{b}{b+2}I$，少于真实的 $I$。若反过来用 (21.4) 当本构，并令无流稳态 $T_{\mathrm P}(A)=I$，则 $A$ 必形如 $aI$，解得 $a=b/(b+d)$，不同于精确的 $b/(b+d+2)$。后者的分母多出的 $2$ 来自径向概率平均，不是舍入误差。

## 21.3　迹总被低估，并不意味着每个方向都被低估

**定理 21.2（Jensen 只给总回弹的迹界）。** 若 $|R|^2<b$ 几乎处处，且 $\mathbb E\big[|R|^2/(1-|R|^2/b)\big]<\infty$，则
$$
 \operatorname{tr}T\ge\operatorname{tr}T_{\mathrm P}(A).
\tag{21.5}
$$
非恒定伸长时严格。一般既不保证 $T-T_{\mathrm P}$ 半正定，也不保证其半负定。

**证明。** 将 $X=|R|^2$ 代入 $\varphi(x)=x/(1-x/b)$，在 $[0,b)$ 上有 $\varphi''(x)=2/[b(1-x/b)^3]>0$。$\operatorname{tr}A=\mathbb E X<b$，Jensen 给 $\operatorname{tr}T=\mathbb E\varphi(X)\ge\varphi(\mathbb E X)=\operatorname{tr}T_{\mathrm P}(A)$，且严格凸时取等当且仅当 $X$ 几乎处处为常数。若只挑一个方向，权重换成 $(e\cdot R)^2$，它可以与伸长相关，因此不能照抄这个 Jensen 证明。具体取二维 $b=10$，让 $R$ 等概率位于 $(1,0)$ 与 $(0,2)$（也可给各自配上反向，保持均值零），则
$$
 T=\operatorname{diag}(5/9,10/3),\quad
 T_{\mathrm P}=\operatorname{diag}(2/3,8/3),\quad
 T-T_{\mathrm P}=\operatorname{diag}(-1/9,2/3).
$$
一个方向低估，另一个方向反而高估，迹仍满足 (21.5)。

## 21.4　平衡归一化可以校准零点，不能使闭合变精确

为同[第十六章](16_fene_p_trace_barrier_and_free_energy.md)的写法比较，设 $A_0=b/(b+d+2)$，做 $A'=A/A_0$，令缩放后的上界 $B=b/A_0=b+d+2$。未校准的 (21.4) 此时形如 $A_0A'/(1-\operatorname{tr}A'/B)$，在 $A'=I$ 仍给 $b/(b+2)I$。若再把该模型应力因子按此平衡值归一，就变为
$$
 \frac{B-d}{B-\operatorname{tr}A'}\,A' .
\tag{21.6}
$$
这和第十六章的形式相同，参数在那里记作 $b$，在这里是归一后的 $B$。它让无流平衡处的闭合矩恰为 $I$，并未改变原来的微观平均包含整段分布的事实。用同一个字母同时指微观上界和归一后的模型上界，会造出一个看似矛盾、实则来自单位的比较。

## 习题

<div data-mb-exercise="ch21-ex01">

**习题 21.1。** 取 $b=10,d=2$，算真实无流 $A_{\mathrm{eq}}$ 与 $T_{\mathrm{eq}}$，未校准的 $T_{\mathrm P}(A_{\mathrm{eq}})$，并求未校准闭合方程给出的平衡构象。

</div>

<div data-mb-exercise="ch21-ex02">

**习题 21.2。** 取 $b=8,d=3$，从 Beta 密度算 $S=|R|^2/b$ 的一阶矩、二阶矩与方差，用它们复核精确的对角构象元。

</div>

<div data-mb-exercise="ch21-ex03">

**习题 21.3。** 在定理 21.2 的两种长度例中细算 $A$、$T$、$T_{\mathrm P}$ 及两迹之差；说明为什么选择一条坐标轴检查，就可能得到与总迹相反的误差号。

</div>

<div data-mb-exercise="ch21-ex04">

**习题 21.4。** 二维 $b>1$，以概率 $3/4$ 取第一轴上的正负单位向量（两种符号等概率），以概率 $1/4$ 取第二轴上的相应向量。这个分布不各向同性，是否仍满足 $T=T_{\mathrm P}$？算出两矩。

</div>

<div data-mb-exercise="ch21-ex05">

**习题 21.5。** $b=10,d=2$ 时，把真实微观平衡缩放到 $A'=I$。算 $B$，给出在 $A'=I$ 和 $A'=\operatorname{diag}(2,1)$ 时式 (21.6) 的结果；为什么第二个结果不是精确的微观回弹张量？

</div>

[解答见本册习题解答](SOLUTIONS.md#第二十一章)。
