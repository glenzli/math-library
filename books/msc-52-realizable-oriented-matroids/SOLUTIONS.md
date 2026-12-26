# 习题解答

## 第一章

<div data-mb-solution="rom01-six-minors-answer" data-mb-for="rom01-six-minors">

**解答 1.1。** 对两列 $(x_i,y_i),(x_j,y_j)$，子式是 $x_i y_j-x_j y_i$。按题设顺序，六个数分别为
$1,1,2,-2,1,5$，所以符号表为 $(+,+,+,-,+,+)$。交换 $1,3$ 的顺序会翻转其子式的符号，因此 $\chi(3,1)=-1$。

</div>

<div data-mb-solution="rom01-reorientation-answer" data-mb-for="rom01-reorientation">

**解答 1.2。** 原表按 $12,13,14,23,24,34$ 为 $(+,+,-,-,-,-)$。只改变第二列使 $12,23,24$ 对应的三项反号，其余不变。新表是 $(-,+,-,+,+,-)$。例如 $12$ 的符号改变而 $13$ 仍为 $+$，因此不能通过整体乘以 $-1$ 得到新表。

</div>

<div data-mb-solution="rom01-inconsistent-signs-answer" data-mb-for="rom01-inconsistent-signs">

**解答 1.3。** 取第一章的恒等式，令 $I$ 为空，$(a,b,c,d)=(1,2,3,4)$。按题设，$\Delta_{12}\Delta_{34}>0$，$\Delta_{13}\Delta_{24}<0$，$\Delta_{14}\Delta_{23}>0$。计入中间负号后，恒等式的三项全为正，所以不可能相加为零。该符号要求无实向量构型实现。

</div>

<div data-mb-solution="rom01-exchange-answer" data-mb-for="rom01-exchange">

**解答 1.4。** 按 $1,4,5$ 排列的三列是 $e_1,e_1+e_2,e_2+e_3$。先从第二列减去第一列，再从第三列减去新第二列，得到单位矩阵，所以原行列式为一。此处 $B\setminus C=\{2,3\}$、$C\setminus B=\{4,5\}$。

删去 $2$ 时，剩余列张成 $\operatorname{span}(e_1,e_3)$。$v_4$ 和 $v_5$ 的 $e_2$ 分量都非零，故任一个都可替换。删去 $3$ 时，剩余列张成 $\operatorname{span}(e_1,e_2)$。$v_4$ 在这个空间内，$v_5$ 的 $e_3$ 分量非零，所以只有 $5$ 可替换。

</div>

<div data-mb-solution="rom01-affine-triangle-orientation-answer" data-mb-for="rom01-affine-triangle-orientation">

**解答 1.5。** 用 $\Delta_{ijk}=\det(p_j-p_i,p_k-p_i)$ 计算。按 $123,124,134,234$，原来的四个行列式都等于一。换点后，它们依次为 $1,1/4,-1/2,1/4$。例如 $134$ 的列为 $(1,1)$ 与 $(3/4,1/4)$，行列式为 $1/4-3/4=-1/2$。所以原符号表是 $(+,+,+,+)$，新表是 $(+,+,-,+)$。两组的所有三元子集都是无向基，但定向基符号在 $134$ 上不同，且两表不是整体反号。

</div>

## 第二章

<div data-mb-solution="rom02-cofactor-relation-answer" data-mb-for="rom02-cofactor-relation">

**解答 2.1。** 三个带交替符号的子式是
$\det(e_2,e_1+e_2)=-1$、$-\det(e_1,e_1+e_2)=-1$ 和 $\det(e_1,e_2)=1$。第一坐标为 $-1+0+1=0$，第二坐标为 $0-1+1=0$，所以关系成立。若第三列改成 $-e_1-e_2$，第一、第二个带符号子式反号，而第三个不变，得到 $(1,1,1)$。新回路的两种符号写法为全正和全负，其中一个符号部分为空。这是线性构型允许的情形。

</div>

<div data-mb-solution="rom02-parallel-and-zero-answer" data-mb-for="rom02-parallel-and-zero">

**解答 2.2。** 由于 $v_5$ 为零，$\{5\}$ 是最小支撑，任何含 $5$ 的更大支撑都不最小。$v_1,v_2$ 非零且成比例，因此 $\{1,2\}$ 也是最小依赖。避开 $5$ 且在 $1,2$ 中最多取一个的子集，是由三个坐标轴上互异方向的非零向量组成，必独立，所以没有其他最小支撑。取 $J=(3,4)$ 时，两个系数是

$$
 \det(v_2,v_3,v_4)=2,\qquad
 -\det(v_1,v_3,v_4)=-1 .
$$

关系为 $2v_1-v_2=0$，两个符号部分分别是 $\{1\}$ 与 $\{2\}$。

</div>

<div data-mb-solution="rom02-square-radon-answer" data-mb-for="rom02-square-radon">

**解答 2.3。** 对提升向量，按 $123,124,134,234$ 计算的四个三阶子式均为 $4$。所以四点依赖而任意三点独立，支撑最小。依次省略 $1,2,3,4$ 并加交替符号，得系数 $(4,-4,4,-4)$，正侧为 $\{1,3\}$，负侧为 $\{2,4\}$。归一化以后，两边分别是 $\frac12p_1+\frac12p_3$ 与 $\frac12p_2+\frac12p_4$，共同值为 $(1,1)$。由定理 2.3，交点唯一。

</div>

<div data-mb-solution="rom02-collinear-radon-answer" data-mb-for="rom02-collinear-radon">

**解答 2.4。** 前三点互不相同而共线，所以每对仿射独立，三点仿射依赖。只要取 $p_4$ 与前三点中的两个，就组成非退化三角形，所以其他三元组独立。四元组包含前三点，无法成为最小支撑。最小支撑只有 $\{1,2,3\}$，系数可取 $(2,-3,1)$，因为 $2p_1-3p_2+p_3=0$ 且系数和为零。Radon 两侧为 $\{1,3\}$ 与 $\{2\}$，交点是 $\frac23p_1+\frac13p_3=p_2=(1,0)$。

</div>

<div data-mb-solution="rom02-added-labels-answer" data-mb-for="rom02-added-labels">

**解答 2.5。** 前三点的齐次关系系数为 $(1,-2,1)$。所以两侧是 $\{p_1,p_3\}$ 与 $\{p_2\}$，对应凸包 $[0,2]$ 和 $\{1\}$，交点为 $1$。若把 $p_4=3$ 分到第一组，两个凸包变为 $[0,3]$ 和 $\{1\}$，交仍只有 $1$。若分到第二组，两个凸包变为 $[0,2]$ 和 $[1,3]$，交为整个 $[1,2]$。因此添入标签可以保留相交而改变唯一性。

</div>
