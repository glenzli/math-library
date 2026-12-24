# 第五十四章　环面截面的 Hilbert 多项式：半开单纯锥与 Ehrhart 计数

第四十一章把全局截面基对应到整数格点。如果将一个全局生成的 Cartier 除子乘整数 $n$，其截面数便成为多面体 $nP$ 中的格点数。格点数为何是关于 $n$ 的多项式，而不是一般不规则的离散函数？本章引入一种精确的半开锥分解，不重复计数各个单纯形的公共面。它既证明多项式性，也给出次数、首项系数与非负 Hilbert 分子的来源。

## 54.1 从多面体升到锥

设 $M$ 是秩 $r\ge1$ 的格，$P\subset M_\mathbb R$ 为满维格多面体，即由有限多个格点生成的有界满维凸包。定义
$$
 L_P(n)=\#(nP\cap M),\qquad n\in\mathbb Z_{\ge0},\quad L_P(0)=1.
$$
在格 $\widetilde M=M\oplus\mathbb Z$ 中，用末坐标作高度，构造锥
$$
 C_P=\{(tu,t):u\in P,\ t\ge0\}.
 \tag{54.1}
$$
这是维数 $r+1$ 的有理强凸锥。高度为 $n>0$ 的格点与 $nP$ 中的格点一一对应；零高度只有原点。因此格点的普通生成函数等于
$$
 \sum_{x\in C_P\cap\widetilde M}z^{\operatorname{ht}(x)}
 =\sum_{n\ge0}L_P(n)z^n.
 \tag{54.2}
$$
当 $D$ 是环面簇上的全局生成 Cartier 除子并且 $P=P_D$ 满维时，由第四十一章的截面基及乘法公式，(54.2) 也是截面环 $\bigoplus_{n\ge0}H^0(X,\mathcal O(nD))$ 的 Hilbert 级数。这里的每个次数分量有限维，即使截面环并非一次生成也成立。

## 54.2 单纯锥的半开区域

先将 $P$ 三角剖分成顶点仍为格点的满维单纯形，顶点可以只用原多面体的顶点。具体可固定所有顶点全序，采用递归拉伸剖分：以首顶点 $v$ 对不含 $v$ 的各个面递归剖分，并取 $v$ 与所得最高维边界单纯形的凸包。该过程覆盖多面体，因为由 $v$ 出发的射线沿多面体到达不含 $v$ 的某个面；相邻边界面上的递归剖分因使用同一个顶点顺序而在公共面上一致。最后一点可在维数上归纳：限制到公共面，其首顶点与递归的规则均由该面的顶点顺序决定；含首顶点的面是相应的锥接，不含者直接沿用递归剖分。这样所得各单纯形交于公共面。取各单纯形的锥，得到覆盖 $C_P$ 的满维单纯锥 $C_i$。

每个 $C_i$ 有一组实线性独立的生成向量
$$
 b_0=(v_0,1),\ldots,b_r=(v_r,1)\in\widetilde M.
$$
选 $w\in\operatorname{int}C_P$ 且不在任何 $C_i$ 的余维一面所张成的线性超平面上。这样的点存在：内点组成非空开集，有限个真超平面的并没有内部。对 $C_i$ 相应基展开 $w=\sum_j\beta_j b_j$，于是所有 $\beta_j\ne0$。定义半开锥
$$
 C_i^+=\left\{\sum_{j=0}^r a_j b_j:
   a_j\ge0\text{ 若 }\beta_j>0,\quad
   a_j>0\text{ 若 }\beta_j<0\right\}.
 \tag{54.3}
$$
这相当于选择那些满足 $x+\varepsilon w\in\operatorname{int}C_i$ 对充分小的 $\varepsilon>0$ 成立的 $x\in C_i$。

**分解引理。** $C_P$ 是各 $C_i^+$ 的不交并。

对任意 $x\in C_P$，因为 $w$ 是 $C_P$ 的内点，$x+\varepsilon w$ 对所有 $\varepsilon>0$ 都在 $C_P$ 内部（例如将 $w$ 周围的小球平移缩放即可验证）。由有限个真超平面及 $w$ 的一般位置，充分小的正 $\varepsilon$ 下，这个扰动点不会落在任何单纯锥的边界上，也不会跨过其中任何超平面：若线性式在 $x$ 上为零，沿 $w$ 后符号固定；若非零，取 $\varepsilon$ 小即可保持符号。故它恰落在固定的某个 $\operatorname{int}C_i$ 中。取 $\varepsilon\downarrow0$ 得 $x\in C_i$，继而由坐标符号判据得 $x\in C_i^+$。相反，一个点若同时属于两个半开锥，则其充分小的扰动落在两个单纯锥的内部，违反剖分的不交内部性。于是分解得证。

## 54.3 半开基本平行体与生成函数

对一个 $C_i^+$，定义半开基本平行体
$$
 \Pi_i^+=\left\{\sum_{j=0}^r t_j b_j:
 t_j\in[0,1)\ \text{若 }\beta_j>0,\quad
 t_j\in(0,1]\ \text{若 }\beta_j<0\right\}.
$$
任意 $x=\sum_j a_j b_j\in C_i^+\cap\widetilde M$ 唯一写成
$$
 x=p+\sum_{j=0}^r q_j b_j,\qquad
 p\in\Pi_i^+\cap\widetilde M,\quad q_j\in\mathbb Z_{\ge0}.
 \tag{54.4}
$$
对要求 $a_j\ge0$ 的坐标取 $q_j=\lfloor a_j\rfloor$；对要求 $a_j>0$ 的坐标取 $q_j=\lceil a_j\rceil-1$。余数正好落在规定区间，且 $q_j\ge0$，唯一性也由区间长度一及端点的一开一闭得到。由于 $x,b_j$ 均为格点，$p$ 仍为格点。反过来 (54.4) 的每种选择都给出半开锥的格点。每个 $b_j$ 高度为一，故生成函数为
$$
 \sum_{x\in C_i^+\cap\widetilde M}z^{\operatorname{ht}(x)}
 =\frac{\sum_{p\in\Pi_i^+\cap\widetilde M}z^{\operatorname{ht}(p)}}{(1-z)^{r+1}}.
$$
各分子均为有限多项式，系数为非负整数。又因 $w$ 高度为正，$\sum_j\beta_j>0$，至少一个系数 $\beta_j>0$，所以至少一个 $t_j<1$。于是 $\operatorname{ht}(p)=\sum_jt_j<r+1$；整数高度只在 $0,\ldots,r$ 之间。

将所有单纯锥的结果相加，得
$$
 \boxed{\sum_{n\ge0} L_P(n)z^n
       =\frac{h_P^*(z)}{(1-z)^{r+1}},
 \quad h_P^*(z)=\sum_{j=0}^r h_j^*z^j,\ h_j^*\in\mathbb Z_{\ge0}.}
 \tag{54.5}
$$
常数项 $h_0^*=1$，因为左侧常数项为一。分子称 Ehrhart 的 $h^*$ 多项式，它与具体剖分或 $w$ 的选取无关，因左侧及分母已经唯一确定它。

## 54.4 多项式性与归一化体积

把 (54.5) 右侧按 $z$ 展开，利用 $(1-z)^{-r-1}=\sum_{n\ge0}\binom{n+r}{r}z^n$，得到
$$
 \boxed{L_P(n)=\sum_{j=0}^r h_j^*\binom{n+r-j}{r}\qquad(n\ge0).}
 \tag{54.6}
$$
这里对任意实数 $x$，$\binom{x}{r}=x(x-1)\cdots(x-r+1)/r!$ 是多项式。对 $j>n\ge0$，整数 $n+r-j$ 位于 $0,\ldots,r-1$，故该项为零，与系数抽取一致。因此 (54.6) 证明了整数膨胀参数上的格点数由一个次数至多 $r$ 的多项式给出（Ehrhart 多项式），而不是仅对充分大的参数成立。

首项系数为 $h_P^*(1)/r!$，正性来自 $h_0^*=1$，故次数恰为 $r$。为识别系数，注意 $\Pi_i^+$ 中的格点恰代表商群
$$
 \widetilde M/(\mathbb Zb_0+\cdots+\mathbb Zb_r).
$$
不再要求 $q_j\ge0$ 时，(54.4) 的取整法对任意格向量都给唯一代表。故该平行体格点数等于格指数，即 $|\det(b_0,\ldots,b_r)|$。从其余列减第一列，并沿末行展开，绝对值成为 $|\det(v_1-v_0,\ldots,v_r-v_0)|$，等于 $r!$ 乘单纯形的格归一化 Lebesgue 体积（格的基本平行体积取一）。单纯形内部不交，交界体积零，故
$$
 h_P^*(1)=r!\operatorname{vol}_M(P),\qquad
 L_P(n)=\operatorname{vol}_M(P)n^r+O(n^{r-1}).
 \tag{54.7}
$$
应用于满维截面多面体，即得环面线丛的截面增长系数。如果 $D$ 还给出射影嵌入，则由这种 Hilbert 多项式的最高次项可读出相应的射影次数；这不需要把每个格多面体都假设为一次生成。

## 54.5 Reeve 四面体的 Hilbert 分子

回到第四十一章的四面体
$$
 P=\operatorname{conv}(0,e_1,e_2,(1,1,h)),\quad h\ge2.
$$
其升高锥本身是单纯锥。取内部扰动 $w$，所有系数正，因此基本平行体的系数区间均为 $[0,1)$。写格点为 $\sum_{j=0}^3t_jb_j$；第三空间坐标为 $ht_3$，故 $t_3=a/h$，$a=0,\ldots,h-1$。若 $a=0$，由其他空间坐标及高度的整性，全部 $t_j$ 为零。若 $a>0$，前两个空间坐标分别是 $t_1+t_3,t_2+t_3\in(0,2)$，整数性给 $t_1=t_2=1-a/h$。为使高度为整数且 $0\le t_0<1$，只能选 $t_0=a/h$，其高度为二。因此
$$
 h_P^*(z)=1+(h-1)z^2,\qquad
 L_P(n)=\binom{n+3}{3}+(h-1)\binom{n+1}{3}.
$$
一次只有四个格点，而格归一化体积为 $h/6$。二次新截面的出现正与前文证明的一次生成失败相吻合。这也说明 Hilbert 分子的正系数不意味着相应次数的每个截面都是一次截面的乘积。

## 习题

<div data-mb-exercise="ch54-ex01">

求单位格单纯形 $\operatorname{conv}(0,e_1,\ldots,e_r)$ 的 $h^*$ 多项式及 Ehrhart 多项式，并从弱整数合成的角度验证后者。

</div>

<div data-mb-exercise="ch54-ex02">

设 $P=[0,a]\times[0,b]$，$a,b$ 为正整数。直接计数求 $L_P(n)$，由 (54.6) 计算 $h_P^*(z)$，并验证其系数和为两倍面积。

</div>

<div data-mb-exercise="ch54-ex03">

设 $P$ 为顶点 $(0,0),(2,0),(0,2)$ 的格三角形。求 Ehrhart 多项式、$h^*$ 多项式及归一化面积。

</div>

<div data-mb-exercise="ch54-ex04">

在 $P=[0,1]^2$ 的升高锥中，沿对角线从 $(0,0)$ 到 $(1,1)$ 将其分成两个升高三角形锥。分别计算闭锥的生成函数，再解释直接相加时重复计算的部分，并用减去公共面的方法求 $h_P^*(z)$。

</div>

<div data-mb-exercise="ch54-ex05">

对正文中的 Reeve 四面体取 $h=5$，用局部基本平行体计数公式计算 $L_P(1),L_P(2),L_P(3)$。比较 $L_P(2)$ 与由一次四个格点的无序二重选择至多产生的不同格点数。

</div>
