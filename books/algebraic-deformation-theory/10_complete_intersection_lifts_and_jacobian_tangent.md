# 第十章　仿射完全交的平坦提升与 Jacobian 切空间

第八章证明一条方程在 Artin 底环上抬升时，不会丢掉原来的模基。若有好几条方程，能不能任意抬升，要看后面的方程在前面各条取商之后，是否还保持乘法单射。正则序列正好保证这一点。本章先逐条建立自由性，再在双数上将所有换坐标的影响放进一个 Jacobian 矩阵。这样可以区分平坦性与一阶形变参数，也能看到没有正则序列时，平坦性从哪一步失效。

## 10.1　在幂零底环上抬升单射

令 $R$ 为带剩余域 $k$ 的局部 Artin $k$-代数，极大理想为 $\mathfrak m$。以下只讨论仿射多项式环 $S_R=R[x_1,\ldots,x_n]$，其特殊纤维记为 $S=k[x_1,\ldots,x_n]$。令 $f_1,\ldots,f_c$ 为 $S$ 上的正则序列：理想是适当的，每个 $f_i$ 在前面方程的商上乘法单射。记 $A=S/(f_1,\ldots,f_c)$。

**引理 10.1（在自由模上从特殊纤维检测）。** 设 $M$ 为任意自由 $R$-模，$L:M\to M$ 是线性映射。若 $L$ 在 $M/\mathfrak mM$ 上诱导单射，则 $L$ 单射，且余核为自由 $R$-模。

**证明。** 首先，任意两个自由 $R$-模之间的映射若模 $\mathfrak m$ 为同构，它本身就是同构。为了证明这点，可以用自由模基逐个抬升特殊纤维上的逆，得到一个线性映射 $G$；复合的两组误差都把各自的模送入其 $\mathfrak m$ 倍。这样的误差算子迭代 $s$ 次后落入 $\mathfrak m^s$ 倍，而 $\mathfrak m$ 幂零，故用有限几何级数可逆化两个复合，原映射有左逆及右逆。

现在选 $k$-空间 $M/\mathfrak mM$ 中 $\operatorname{im}\bar L$ 的一份补空间基，逐个选提升 $v_j\in M$。由假设，映射
$$
M\oplus\bigoplus_j R e_j\longrightarrow M,\qquad
(m,\sum_j c_j e_j)\longmapsto L(m)+\sum_j c_j v_j
$$
模 $\mathfrak m$ 为同构，因而本身同构。第一分量的像是 $L(M)$，所以 $L$ 单射，余核同构于自由的第二分量。$\square$

**定理 10.2（完全交的任意方程提升是平坦的，且已给出全部形变）。** 任取还原为 $f_i$ 的 $F_i\in S_R$，它们在 $S_R$ 上仍为正则序列，且 $S_R/(F_1,\ldots,F_c)$ 是自由 $R$-模。反过来，任何给了特殊纤维标记 $B/\mathfrak m B\cong A$ 的平坦交换 $R$-代数 $B$，都带标记同构于某个这样的商。

**证明。** 从自由模 $S_R$ 出发，假设前 $i-1$ 条方程的商是自由模。它的特殊纤维是 $S/(f_1,\ldots,f_{i-1})$，所以乘 $F_i$ 的还原是乘 $f_i$，为单射。引理 10.1 给出在该商上乘 $F_i$ 单射及新商仍自由。逐条归纳，最终商的特殊纤维为非零的 $A$，故提升的理想也适当。

反过来，在 $B$ 中选原坐标的提升，得 $\Phi:S_R\to B$。模 $\mathfrak m$ 时它满射，所以其余核 $Q$ 满足 $Q=\mathfrak m Q$；迭代并用幂零性知 $Q=0$，不必假设其有限生成。令 $J=\ker\Phi$。因 $B$ 平坦，张量 $k$ 后，$J/\mathfrak mJ\to S$ 仍为单射，像恰为 $(f_1,\ldots,f_c)$。在 $J$ 中抬升各 $f_i$ 为 $F_i$；它们的像生成 $J/\mathfrak m J$，故对 $J/(F_1,\ldots,F_c)$ 再用同一个幂零性论证，得到 $J=(F_1,\ldots,F_c)$。这就给出所需带标记同构。$\square$

特别地，若另一个局部 Artin 底环满射到 $R$ 且保剩余域，任取方程在较大底环中的提升，便得到原形变的一个平坦提升。这是仿射完全交无障碍的具体含义，不是对任意非仿射空间的断言。

## 10.2　双数上，坐标改变所能消去的方向

现在令 $R=k[\varepsilon]/(\varepsilon^2)$。任一形变可写为 $F_i=f_i+\varepsilon g_i$。在向量空间 $A^c$ 中将 $g_i$ 理解为模理想的类，记
$$
J_f:A^n\longrightarrow A^c,\qquad
(a_j)_j\longmapsto\left(\sum_{j=1}^n a_j\frac{\partial f_i}{\partial x_j}\right)_i .
$$

**定理 10.3（一阶形变由 Jacobian 余核分类）。** 对固定的特殊纤维标记，带标记同构类与
$$
T^1=\operatorname{coker}(J_f:A^n\to A^c)
\tag{10.1}
$$
中的元素一一对应。代表为 $(g_i)_i$ 在这个商中的类。

**证明。** 设两组方程为 $F_i=f_i+\varepsilon g_i$、$F_i'=f_i+\varepsilon g_i'$。任何带标记同构可在目标多项式环里为每个坐标选一个代表。模 $\varepsilon$ 时它与 $x_j$ 相差 $(f_i)_i$ 的组合；减去同系数的 $F_i'$ 后，可写成 $x_j+\varepsilon a_j$。这一组代换 $\Psi$ 是自同构，其逆为 $x_j-\varepsilon a_j$。直接展开得
$$
\Psi(F_i)-F_i'
=\varepsilon\left(g_i-g_i'+\sum_j a_j\,\partial_j f_i\right).
$$
如果原映射是同构，左边在目标商中必须为零。该商作为 $R$-模自由，故其中乘 $\varepsilon$ 杀掉一个元素恰在该元素的特殊纤维为零时成立。这就说明 $(g_i-g_i')_i$ 在 $A^c$ 中属于 $J_f$ 的像。

反之，若差在此像中，选取符号合适的 $a_j$ 使括号中每项属于 $(f_1,\ldots,f_c)$。因为 $\varepsilon f_i=\varepsilon F_i'$，就有 $\Psi(F_i)\in(F_i')_i$，所以代换诱导带标记的商映射。它模 $\varepsilon$ 是恒等，两侧为自由 $R$-模，因此按引理 10.1 证明中的自由模比较，它本身也是同构。这样恰得 (10.1)。$\square$

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 令 $R=k[\varepsilon]/(\varepsilon^3)$，取 $F_1=x^2+\varepsilon y$、$F_2=y^2+\varepsilon x+\varepsilon^2$。证明 $1,x,y,xy$ 为商的 $R$-基，并求 $x^2y^2$ 和 $x^4$ 的基坐标。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 在 $k[x,y]$ 中检查 $x^2,xy$ 不是正则序列。对双数上的提升 $(x^2+\varepsilon,xy)$，证明所得商不平坦。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 计算 $A=k[x,y]/(x^2,y^3)$ 的一阶形变空间，比较 $\operatorname{char}k$ 不为 $2,3$、等于 $2$、等于 $3$ 三种情形。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 设 $\operatorname{char}k\ne2$，取方程 $y-x^2,y^2$。直接从两行 Jacobian 的余核读出 $T^1$。将第一条方程改成 $y-x^2+\varepsilon$ 后，消去 $y$ 并给出所得单方程的扰动。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 设 $R'=k[\varepsilon,\delta]/(\varepsilon^2,\delta^2,\varepsilon\delta)$。比较 $R'$ 上的两组方程 $(x^2+\varepsilon y,y^2)$ 和 $(x^2+\varepsilon y,y^2+\delta)$：证明它们都是平坦的、在 $\delta=0$ 时相同，却不能带标记同构。可先将 $\varepsilon$ 置零再比较。

</div>
