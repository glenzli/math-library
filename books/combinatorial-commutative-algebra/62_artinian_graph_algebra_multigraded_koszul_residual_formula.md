# 第六十二章　Artinian 图代数的多分次 Koszul 公式：双次数变量如何删去邻域

加叶图的末端 Betti 数可由原图极大独立集直接读出，而全部 Betti 数则需要理解每个同调次数的 Koszul 复形。由于 Artinian 约化中的变量平方全为零，一个变量在 Koszul 多分次中最多出现两次；出现两次时，它必在楔积中出现，同时也必在单项式系数中出现。这个强制选择会禁止其邻点再进入单项式系数，从而使复杂的非平方自由 Koszul 多分次变成某个剩余诱导子图的独立集复形。只要把这一变换中的同调次数和符号处理正确，就可以得到完整的多分次 Betti 公式，为下一章的统一求和提供基础。

## 62.1 按二重次数和一次次数划分变量

设 $H$ 是有限简单图，顶点集 $V$。考察前面得到的 Artinian 图代数
$$
 A_H=K[x_v:v\in V]/(x_v^2,\ x_vx_w:\{v,w\}\in E(H)).
$$
其基为独立集单项式 $x_I$，每个变量在非零基单项式中的次数至多为一。以 $S=K[x_v:v\in V]$ 为多项式环，Koszul 复形 $A_H\otimes_S K_\bullet(x;S)$ 计算 $\operatorname{Tor}^S(A_H,K)$。其中 $e_v$ 的多次数与 $x_v$ 相同，均在第 $v$ 个坐标为一。

固定多分次 $\gamma\in\mathbb N^V$。若某一坐标至少为三，则该多分次上任何 Koszul 链项都为零：系数中该变量指数至多一，楔积中也至多出现一次。故只需讨论 $\gamma$ 的坐标在 $\{0,1,2\}$ 中的情形。定义
$$
 D=\{v:\gamma_v=2\},\qquad W=\{v:\gamma_v=1\},
$$
两集合不交。写 Koszul 基元为 $x_I e_F$（其中 $e_F$ 表示按固定全序递增排列的楔积），则 $\chi_I+\chi_F=\gamma$。对 $D$ 中的每个点，它必须同时属于 $I,F$；对 $W$ 中的每个点，它恰属于二者之一。因此有
$$
 I=D\cup J,\qquad F=D\cup(W\setminus J),\qquad J\subseteq W.
$$
若 $D$ 不是独立集，则不存在这样的非零系数基元。若 $D$ 独立，记开邻域
$$
 N_H(D)=\{v\in V:\exists\,u\in D,\ \{u,v\}\in E(H)\},
 \qquad W_0=W\setminus N_H(D).
$$
由于 $D$ 已在系数中，$W$ 中与 $D$ 相邻的点都不得再进入系数。因此一个非零基元恰对应 $J\in\operatorname{Ind}(H[W_0])$，其同调次数为
$$
 i=|D|+|W|-|J|.
$$

## 62.2 Koszul 微分变成独立集复形的上链微分

记 $L=D\cup W$，固定其由顶点全序诱导的顺序。前一节中对应 $J$ 的 Koszul 基元记为 $q_J=x_{D\cup J}e_{D\cup(W\setminus J)}$。Koszul 微分从楔积删去一个顶点并乘相应变量。若删去的是 $D$ 中的顶点，因它已在系数中，乘后出现平方而为零。若删去的是 $W\cap N_H(D)$ 中的顶点，则系数包含原图边，仍为零。因此只有 $v\in W_0\setminus J$ 且 $J\cup\{v\}$ 独立时微分有非零项 $q_{J\cup\{v\}}$。其符号为
$$
 (-1)^{|\{f\in D\cup(W\setminus J):f<v\}|}.
$$

记 $c(v)=|\{a\in L:a<v\}|$。因为在 $v$ 之前的顶点恰分为楔积与 $J$ 两部分，上述符号等于 $(-1)^{c(v)+|\{j\in J:j<v\}|}$。对 $J$ 对应的基元作符号变换，令
$$
 \varepsilon(J)=(-1)^{\sum_{j\in J}c(j)},
 \qquad q_J\longmapsto\varepsilon(J)[J]^* ,
$$
其中 $[J]^*$ 为独立集复形中面 $J$ 的上链对偶基元。对于每个合法的增添项 $J\subset J\cup\{v\}$，有 $\varepsilon(J\cup\{v\})=(-1)^{c(v)}\varepsilon(J)$。因而 Koszul 的符号在映射下恰变成增添顶点的单纯上链符号 $(-1)^{|\{j\in J:j<v\}|}$。此映射是各次基之间的双射，所以给出复形同构（将同调次数反向重新编号为上链次数）。

面 $J$ 的上链次数为 $|J|-1=|D|+|W|-i-1$。这里使用增强上链，故空集对应次数 $-1$；若 $W_0$ 为空，独立集复形只含空面，恰有一维 $-1$ 次约化上同调。这是公式的一个重要边界情形。

## 62.3 完整的多分次 Betti 公式

因此在 $D$ 独立并且 $\gamma$ 全部坐标不超过二时，
$$
 \boxed{\displaystyle
 \beta_{i,\gamma}(A_H)=
 \dim_K\widetilde H^{|D|+|W|-i-1}
 \bigl(\operatorname{Ind}(H[W\setminus N_H(D)]);K\bigr).}
$$
若 $D$ 非独立或有大于二的坐标，则 $\beta_{i,\gamma}=0$。本章公式推广了普通边理想商环的平方自由 Hochster 计算：如果 $D$ 为空，剩余图就是 $H[W]$，多分次 $W$ 上的 Betti 数恰等于原普通边理想商环的相应数；如果 $D$ 非空，强制的系数顶点删去其邻域，且使同调次数中增加 $|D|$，总次数中增加 $2|D|$。

这还解释了[加叶图 Artinian 约化的末端 Betti](59_whiskered_graph_socle_last_betti_and_levelness.md)公式。若取最高同调次数 $i=|V|$，要有非零项必须 $D\cup W=V$，否则 Koszul 楔积不够长。此时上链次数是 $-1$，只有当 $W\setminus N_H(D)$ 为空时才不为零。这个条件恰是 $D$ 为极大独立集，且此时该多分次只贡献一。其总次数为 $2|D|+|V|-|D|=|V|+|D|$，与底座直接计算一致。

对于加叶图的面环，线性正则参数约化保持全部总分次 Betti 数，但不保留各新旧变量的原多分次。因此本章的多分次应理解为 $A_H$ 自身按原图变量的多分次，而不是任意团加叶图的自然顶点多分次。

## 习题

<div data-mb-exercise="ch62-ex01">

设 $H$ 为三点路径 $1-2-3$，多分次 $\gamma=(1,2,1)$。列出该多分次对应的所有非零 Koszul 基元、计算微分，并求该多分次的非零 Betti 数。

</div>

<div data-mb-exercise="ch62-ex02">

在三点路径中取 $\gamma=(2,1,1)$。找出 $D,W,W_0$，使用本章公式求出全部 Betti 数，再直接解释这时的 Koszul 微分为何没有同调。

</div>

<div data-mb-exercise="ch62-ex03">

在三点路径中取 $\gamma=(2,1,2)$，证明它给出一个末端 Betti 数。解释为什么该多分次恰对应极大独立集 $\{1,3\}$。

</div>

<div data-mb-exercise="ch62-ex04">

对任意图 $H$，若 $D$ 已包含一条原图边，证明对应的全部 Koszul 链项为零；若 $\gamma$ 有坐标大于等于三，同样证明链项为零。比较这两种消失的原因。

</div>

<div data-mb-exercise="ch62-ex05">

设 $D$ 为空而 $W$ 是三点路径的完整顶点集。计算 $A_H$ 在该平方自由多分次上的所有非零 Betti 数，并与普通边理想商环在该多分次上的数值比较。

</div>
