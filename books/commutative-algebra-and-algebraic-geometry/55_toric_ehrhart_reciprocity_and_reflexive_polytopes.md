# 第五十五章　Ehrhart 互反性与反身多面体：内部截面如何变成边界条件

上一章的半开锥分解把闭多面体的格点按非负整数多项式系数组织起来。本章沿相反方向扰动，得到内部格点的生成函数并证明 Ehrhart 互反定理。它在环面代数几何中的作用是：把正线丛的截面与典范除子扭后的截面对应起来；对于反身多面体，内部格点恰好来自低一次膨胀，从而出现回文的 Hilbert 分子。

## 55.1 相反扰动划分内部

保留第五十四章的满维格多面体 $P$、升高锥 $C_P$、单纯锥剖分 $C_i$ 和一般位置内向量 $w$。对每个 $C_i$，仍写 $w=\sum_j\beta_jb_j$。将 (54.3) 的开闭条件反转，定义
$$
 C_i^-=\left\{\sum_{j=0}^r a_jb_j:
 a_j>0\text{ 若 }\beta_j>0,\quad
 a_j\ge0\text{ 若 }\beta_j<0\right\}.
 \tag{55.1}
$$
这相当于 $x-\varepsilon w$ 对充分小正 $\varepsilon$ 落在 $\operatorname{int}C_i$ 中。

若 $x\in\operatorname{int}C_P$，充分小的 $\varepsilon>0$ 使 $x-\varepsilon w$ 仍在内部。与原来的扰动论证相同，一般位置条件保证它最终落在某个固定单纯锥内部，所以 $x$ 属于唯一 $C_i^-$。如果 $x$ 在 $C_P$ 边界，某个非零支撑线性式 $\ell$ 满足 $\ell(x)=0$ 且 $\ell(C_P)\ge0$。因 $w$ 内部，$\ell(w)>0$，于是 $\ell(x-\varepsilon w)<0$。该扰动点离开 $C_P$，所以不可能属于任一单纯锥内部。由此
$$
 \operatorname{int}C_P=\bigsqcup_i C_i^-.
 \tag{55.2}
$$
这里不仅换了每个锥的开闭边界，而且全局从闭锥变成其严格内部；这一步解释了为何互反性涉及多面体内部格点。

## 55.2 基本平行体的对称与互反定理

相应 $\Pi_i^-$ 由 $\Pi_i^+$ 的各开闭区间反转得到：$[0,1)$ 与 $(0,1]$ 互换。映射
$$
 p\longmapsto b_0+\cdots+b_r-p
$$
把两类基本平行体间逐个系数 $t_j$ 换成 $1-t_j$，给出格点双射，高度变为 $r+1-\operatorname{ht}(p)$。于是依 54.3 的取整展开，内部锥生成函数为
$$
 \sum_{x\in\operatorname{int}C_P\cap\widetilde M}z^{\operatorname{ht}(x)}
 =\frac{z^{r+1}h_P^*(1/z)}{(1-z)^{r+1}}.
 \tag{55.3}
$$
高度 $n$ 的内部锥格点恰对应 $nP$ 的内部格点（$n>0$；因为 $P$ 满维，锥内部由 $t>0$ 与 $u\in\operatorname{int}P$ 刻画）。定义 $I_P(n)=\#(\operatorname{int}(nP)\cap M)$，则
$$
 \sum_{n\ge1} I_P(n)z^n
 =\frac{\sum_{j=0}^r h_j^* z^{r+1-j}}{(1-z)^{r+1}}.
$$
系数抽取给
$$
 I_P(n)=\sum_{j=0}^r h_j^*\binom{n+j-1}{r},\qquad n\ge1.
 \tag{55.4}
$$
当指数过小时，该二项式仍按多项式理解，因 $n+j-1\ge0$ 而自然为零。另一方面，将 (54.6) 的多项式延伸到负整数有
$$
 \binom{-n+r-j}{r}=(-1)^r\binom{n+j-1}{r}
$$
（把每个因子的负号提出并反转顺序）。因此
$$
 \boxed{I_P(n)=(-1)^r L_P(-n)\qquad(n\ge1).}
 \tag{55.5}
$$
这就是 Ehrhart–Macdonald 互反性。右侧 $L_P(-n)$ 指多项式值，不是把负数当作膨胀次数后重新数格点。例如 $P=[0,a]$ 的 $L_P(n)=an+1$，故 $-L_P(-n)=an-1$，确为其中严格内部的格点数。另有 $I_P(1)=h_r^*$，因 (55.4) 中只有 $j=r$ 一项非零。

## 55.3 与环面典范除子的关系

设 $X=X_\Sigma$ 是光滑完备环面簇，$D=\sum_\rho a_\rho D_\rho$ 为全局生成的 Cartier 除子，$P_D$ 满维。为准确地使用内部不等式，假设其扇面正是 $P_D$ 的法扇面（例如 $D$ 是第四十八章严格凸支撑函数所给的 ample 除子）。这时每条射线的约束是一个真正的面约束，所有面不等式也由它们给出。第五十三章取典范除子
$$
 K_X=-\sum_\rho D_\rho.
$$
于是对正整数 $n$，
$$
 P_{nD+K_X}
 =\{m\in M_\mathbb R:\langle m,v_\rho\rangle\ge -na_\rho+1
                        \text{ 对所有 }\rho\}.
$$
对于格点 $m$，左侧配对为整数，故上述约束正等价于 $\langle m,v_\rho\rangle>-na_\rho$。因为这些不等式给出 $nP_D$ 的全部面，右侧刻画的正是其严格内部格点。第四十一章的截面计数因此给
$$
 h^0(X,\mathcal O(nD+K_X))
 =I_{P_D}(n)=(-1)^rL_{P_D}(-n).
 \tag{55.6}
$$
这是利用环面截面基直接得到的等式，不需要先调用一般簇上的 Serre 对偶定理论证。这里保留光滑性以确保涉及的典范除子对应普通线丛，同时法扇面假设明确了为何严格不等式就是内部判据。

## 55.4 反身多面体及其内点平移

另设满维格多面体 $P\subset M_\mathbb R$ 包含原点为严格内点。可用不可约面不等式唯一表示为
$$
 P=\{m:\langle m,v_i\rangle\ge-b_i,\ 1\le i\le s\},
 \tag{55.7}
$$
其中 $v_i\in N=\operatorname{Hom}(M,\mathbb Z)$ 是原始内法向量，$b_i$ 正整数（在该面上用任一格顶点代入）。定义带内法向号的极多面体
$$
 P^\circ=\{v\in N_\mathbb R:\langle m,v\rangle\ge-1
                                     \text{ 对所有 }m\in P\}.
$$
若 $P^\circ$ 也是格多面体，称 $P$ 为反身多面体。

证明这个条件等价于所有 $b_i=1$。首先 $P^\circ=\operatorname{conv}\{v_i/b_i\}$：包含关系的一个方向来自 (55.7)。候选凸包含原点为严格内点，否则分离超平面给某个非零 $m$ 使 $\langle m,v_i/b_i\rangle\ge0$ 对所有 $i$ 成立，这会使整条射线 $\mathbb R_{\ge0}m$ 包含在 $P$ 中，违反有界性。若 $v$ 在候选凸包外，严格分离给 $m$ 使 $\langle m,v\rangle<\min_i\langle m,v_i/b_i\rangle<0$（最后一个不等式由原点为内点保证）。将 $m$ 正比例缩放，使右侧最小值为 $-1$，则 $m\in P$ 而 $\langle m,v\rangle<-1$，所以 $v\notin P^\circ$。反向包含得证。每个 $v_i/b_i$ 确为顶点，因为取原面相对内部的 $m$，它使这个向量配对等于 $-1$ 且对其余向量严格大于 $-1$，由此暴露唯一点。由 $v_i$ 原始，$v_i/b_i$ 在格中当且仅当 $b_i=1$。结论得证。

当 $P$ 反身时，由 (55.7) 的所有 $b_i=1$ 立刻得到
$$
 \operatorname{int}(nP)\cap M=(n-1)P\cap M\qquad(n\ge1).
 \tag{55.8}
$$
因为严格条件 $\langle m,v_i\rangle>-n$ 等价于 $\langle m,v_i\rangle\ge-(n-1)$。取 $n=1$，右侧为原点，故反身多面体仅有这一个内部格点。再将 (55.8) 代入 (55.3)、
(54.5) 比较分子，
$$
 \boxed{h_P^*(z)=z^r h_P^*(1/z).}
 \tag{55.9}
$$
这是以维数 $r$ 为回文长度的对称性，不是只要求实际次数的首尾相同。

## 55.5 回文条件的逆向判据

在 $0\in\operatorname{int}P$ 的假设下，(55.9) 也足以推出 $P$ 反身。事实上由生成函数公式，(55.9) 蕴含每个 $n\ge1$ 的 $I_P(n)=L_P(n-1)$。原点为内点保证 $(n-1)P\subset\operatorname{int}(nP)$：将任一 $(n-1)p$ 看作 $(n-1)p+0$，其中 $0\in\operatorname{int}P$，小范围扰动仍属于 $(n-1)P+P=nP$。于是由计数相等，两者的格点集合相等。

若某面的 $b_i>1$，取该面的有理相对内部点 $m_0$（例如全部面顶点的平均值）。由 $v_i$ 原始可取 $u\in M$ 满足 $\langle u,v_i\rangle=1$。令 $n$ 为充分大的、使 $nm_0\in M$ 的正整数，考虑格点 $m_n=nm_0+u$。对第 $i$ 个面，
$$
 \langle m_n,v_i\rangle=-nb_i+1>-nb_i,
$$
而针对其他面的配对严格大于 $-nb_j$，因为对 $m_0$ 的不等式具有严格余量且将余量乘 $n$ 后最终超过固定的 $u$ 的贡献。故 $m_n\in\operatorname{int}(nP)\cap M$。但
$$
 -nb_i+1< -nb_i+b_i=-(n-1)b_i
$$
推出 $m_n\notin(n-1)P$，与集合相等矛盾。因此所有 $b_i=1$，得到反身性。

由此，在本章规范化条件（满维、格多面体、原点为内点）下，反身性、所有原始面距为一、内点膨胀等式 (55.8)、回文等式 (55.9) 四者等价。几何上若光滑环面簇的反典范除子 $-K_X=\sum_\rho D_\rho$ ample，则其截面多面体正有这些原始面不等式，且其顶点为格点，由此得到反身多面体。反过来利用 (55.7) 构造法扇面，反身多面体给出 Cartier 且 ample 的反典范除子；但该扇面未必光滑，这个逆向构造不保证簇无奇点。

## 习题

<div data-mb-exercise="ch55-ex01">

求标准格单纯形膨胀 $n\operatorname{conv}(0,e_1,\ldots,e_r)$ 的内部格点数，直接计数后验证 (55.5)。

</div>

<div data-mb-exercise="ch55-ex02">

设 $P=[-1,1]^2$，求 $h_P^*$，并直接验证格点膨胀等式 (55.8)。写出本章内法向约定下的极多面体。

</div>

<div data-mb-exercise="ch55-ex03">

取 $P=[-1,2]$，原点为内点。分别计算 $h_P^*(z)$、极多面体及内部膨胀格点数，判断它是否反身并说明回文条件为何失败。

</div>

<div data-mb-exercise="ch55-ex04">

在 $\mathbb P^2$ 上令 $D=dH$，$d$ 为正整数。分别用三角形内部格点和典范除子公式求 $h^0(\mathbb P^2,\mathcal O(nD+K))$，明确何时为零。

</div>

<div data-mb-exercise="ch55-ex05">

设 $P=\operatorname{conv}(\pm e_1,\pm e_2)$。写出四条原始面不等式，求其极多面体。按第一、二坐标绝对值之和分层计算 $L_P(n)$ 和 $h_P^*(z)$，并验证互反及回文性。

</div>
