# 第三十三章　把完备化认成张量换底

在原点附近，把多项式放进形式幂级数环，总像是「多允许一些系数」这么简单。对有限模，这句话可以变成一个等式：原先的有限条关系不变，只把系数延拓到完备环。真正要检验的是两件事：这个换底是否保持所有模的嵌入，以及它是否会把某个非零模完全抹掉。前者来自上一章的正合性；后者需要检查完备化选的是不是包含在每个极大理想里的方向。

## 33.1　有限表示中的关系可以原样换底

仍设 $A$ 为交换 Noether 环、$I\subseteq A$ 为理想。记 $B=\widehat A$，这是逐阶相乘得到的环。任意 $A$ 模的兼容列都自然受 $B$ 作用，故有自然映射
$$
 B\otimes_A M\longrightarrow \widehat M,\qquad
 b\otimes m\longmapsto (b_n\,(m\bmod I^nM))_n .
\tag{33.1}
$$

**定理 33.1（有限模的换底公式）。** 若 $M$ 有限生成，式（33.1）是同构。并且对每个 $n\ge1$，
$$
 B/I^nB\cong A/I^n,\qquad
 \widehat M/I^n\widehat M\cong M/I^nM .
\tag{33.2}
$$

**证明。** 先取有限表示 $A^u\to A^v\to M\to0$。Noether 性保证关系模有限生成；对像与余核形成短正合列，再用[第三十二章的定理 32.2](32_artin_rees_and_exact_completion.md)，得到 $B^u\to B^v\to\widehat M\to0$ 正合，因有限个坐标的兼容列可逐坐标读，所以 $\widehat{A^u}=B^u$、$\widehat{A^v}=B^v$。另一方面，张量右正合也给出同一矩阵 $B^u\to B^v$ 的余核 $B\otimes_A M$。式（33.1）在自由模上就是上述坐标同构，因而在余核上亦为同构。

将公式应用于 $M/I^nM$。这个模被 $I^n$ 消去，故其完备化是它自身。并且普通张量给出
$$
 B\otimes_A(M/I^nM)
    \cong (B\otimes_A M)/I^n(B\otimes_A M).
$$
左侧是 $M/I^nM$，右侧是 $\widehat M/I^n\widehat M$；取 $M=A$ 就得到第一式。所有识别都来自自然投影，因而随 $n$ 的过渡相容。特别地，$B$ 对 $IB$ 进完备，$\widehat M$ 对 $I$ 作用在其上的过滤也完备。

有限关系的角色很清楚：不需要等到全部展开成幂级数，再凭外观猜一个完成的关系。传递的是给定矩阵。但不应把换底公式直接推广到任意非有限模；本章最后一题中的无限直和正好提供反例。

## 33.2　何时平坦，何时还忠实

**定理 33.2（平坦性与忠实判据）。** $B=\widehat A$ 是平坦的 $A$ 模。环映射 $A\to B$ 忠实平坦，当且仅当 $I\subseteq\operatorname{Jac}(A)$。

**证明。** 对有限模的单射，式（33.1）将张量换底变成上一章已经证明保持单射的完备化。现在取任意单射 $U\hookrightarrow V$，把 $U$ 视为子模。若某个 $z\in B\otimes_A U$ 在 $B\otimes_A V$ 中为零，先取由表示 $z$ 所需的有限个 $U$ 元素生成的子模 $U_0$。$z$ 来自 $z_0\in B\otimes_A U_0$。在 $V$ 中证明 $z_0$ 的像为零只需有限次使用张量的双线性和平衡关系；把其中涉及的有限个 $V$ 元素与 $U_0$ 一起纳入一个有限子模 $V_0$，同一零关系已经在 $B\otimes_A V_0$ 中成立。等价地，这是张量与定向并交换的性质。由于 $U_0\subseteq V_0$ 都有限，$z_0$ 必为零；所以 $z=0$。这就证明张量保持任意单射，故 $B$ 平坦。

若 $I$ 包含于 Jacobson 根，则对每个极大理想 $\mathfrak m$，$I$ 在 $A/\mathfrak m$ 上作用为零。由定理 33.1 有 $B\otimes_A A/\mathfrak m\cong A/\mathfrak m\ne0$。对任意非零 $A$ 模 $Q$，择非零元素并取它生成的循环子模 $A/J\subseteq Q$。真理想 $J$ 包含在某极大理想 $\mathfrak m$ 中，于是 $B\otimes_A A/J$ 满到非零的 $B\otimes_A A/\mathfrak m$，本身非零。又由平坦性，它嵌入 $B\otimes_A Q$，所以换底不会杀掉任何非零模。平坦加上反映非零模即为忠实平坦：任一非零态射有非零的像，正合张量保像，故不会把这个态射变成零。

反过来，若 $I$ 不包含于某极大理想 $\mathfrak m$，它在域 $A/\mathfrak m$ 中生成单位理想，因而该模的每个 $I$ 进截断都是零。由式（33.1），$B\otimes_A A/\mathfrak m=0$，但 $A/\mathfrak m\ne0$，故不忠实。

特别地，一个 Noether 局部环在其极大理想处的完备化必忠实平坦。但对于 $k[x]\to k[[x]]$，$(x)$ 不包含于极大理想 $(x-1)$，所以 $k[x]/(x-1)$ 会被杀掉。在幂级数环里 $x-1$ 确实成为单位，逆是 $-\sum_{n\ge0}x^n$。原环嵌入完备环与换底忠实是不同要求。

**推论 33.3（理想延拓后收缩）。** 若 $I\subseteq\operatorname{Jac}(A)$，则对任意理想 $J\subseteq A$，有 $(JB)\cap A=J$，这里收缩指取逆像。

**证明。** 定理 33.1 将 $B/JB$ 认成有限 $A$ 模 $A/J$ 的完备化，并且自然 $A/J\to B/JB$ 就是其完备映射。用第三十二章的推论 32.3，它单射。其核为 $(JB\cap A)/J$，所以核为零即得结论。

## 33.3　从截断直接认出一个形式邻域

取 $A=k[x,y]_{(x,y)}$、$\mathfrak m=(x,y)A$。截断 $A/\mathfrak m^n$ 等于 $k[x,y]/(x,y)^n$：定位时的分母都有非零常数项，写成 $a+h$，其中 $a\in k^\times$、$h\in(x,y)$，其逆在截断中是有限和 $a^{-1}\sum_{j=0}^{n-1}(-h/a)^j$。因此每个兼容列指定了所有单项式的相容系数，而每阶只看总次数小于 $n$ 的系数，给出 $B=k[[x,y]]$。

例如令 $M=A/(y-x^2)$。完备后得到 $k[[x,y]]/(y-x^2)$。把 $y$ 写成 $u+x^2$，得到一对逆的连续替换（反向 $u=y-x^2$）；替换能在每一阶截断中执行，再取逆极限，不用讨论数值收敛。商掉 $u$ 后就得到 $k[[x]]$。这次没有生成一条新方程，只是用适合原点的系数环重新读 $y-x^2=0$。这也是为什么在局部研究代数曲线时，形式变量消元可与有限表示配合使用。

延伸阅读：[Stacks Project，Noether 环完备化及忠实平坦](https://stacks.math.columbia.edu/tag/0BNH)。

## 习题

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 取 $A=k[x]$、$I=(x)$。分别计算 $A/(x^s)$ 与 $A/(x-1)$ 的完备化，其中 $s\ge1$；在 $k[[x]]$ 里用单位和截断直接核对。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 取 $A=k[x,y]_{(x,y)}$、$M=A/(xy)$。证明 $\widehat M$ 的元素可唯一写作 $a+xF(x)+yG(y)$。计算对 $(x,y)^n$ 截断的 $k$ 维数，其中 $n\ge1$。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 在 $A=k[x,y]_{(x,y)}$ 中取 $J=(y-x^2,x^3)$。求 $k[[x,y]]/Jk[[x,y]]$ 的一个 $k$ 基，并用推论 33.3 判断原局部环中 $x^2$ 和 $y^2$ 是否属于 $J$。

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 取 $A=\mathbb Z$、$I=(p)$，其中 $p$ 为素数。若整数 $d>1$ 与 $p$ 互素，为什么 $d$ 在 $\widehat A$ 中可逆？比较 $\mathbb Z/d$ 与 $\mathbb Z/p^s$ 的完备化，判断 $\mathbb Z\to\widehat A$ 是否忠实平坦。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 取 $A=k[x]$、$I=(x)$，令 $M=\bigoplus_{j\ge0}A e_j$。逐阶考虑 $v_n=\sum_{j=0}^{n-1}x^j e_j\bmod x^nM$，证明 $(v_n)_n$ 在 $\widehat M$ 中却不来自 $\widehat A\otimes_A M$。

</div>

[核对本章题解](SOLUTIONS.md#第三十三章)
