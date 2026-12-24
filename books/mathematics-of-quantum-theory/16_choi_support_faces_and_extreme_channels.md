# 第十六章　Choi 支撑面和量子通道的极端点

同一个通道常能写成多种 Kraus 和，但改写一列算符，不等于真的把通道拆成两种可以独立选择的过程。要问它是不是通道集合的极端点，应允许任意两份通道作凸组合，再看能不能回到眼前这一份。Choi 矩阵让这个问题变成一项有限维试验：从非零特征空间中挑一个自伴扰动，稍微往两个方向挪动，检查正性和偏迹能否同时保住。

## 16.1 正性把所有分解约束在原支撑内

设输入、输出维数分别是 $n,m$。按[第七章](07_completely_positive_maps_and_choi.md)的输入在前约定，保迹完全正映射由集合
$$
\mathcal C_{n,m}=\{C=C^\dagger:C\succeq0,\ \operatorname{tr}_{\mathrm{out}}C=I_n\}
$$
中的 Choi 矩阵唯一表示。此集合为紧凸集：闭性直接成立，正矩阵有迹 $n$，故算符范数不超过 $n$。称 $C$ 是极端点，若 $C=tD+(1-t)E$、$0<t<1$、$D,E\in\mathcal C_{n,m}$ 蕴含 $D=E=C$。

记 $S=\operatorname{im}C$，$P_S$ 是到 $S$ 的正交投影。支撑包含在 $S$ 中的自伴矩阵 $H$，是指 $H=P_S H P_S$。它可以有负特征值；“支撑内”说的是允许改动的方向，不要求改动本身是另一份正矩阵。

**引理 16.1（支撑内的双向扰动）。** $C$ 不是极端点，当且仅当存在非零自伴矩阵 $H=P_SH P_S$，使 $\operatorname{tr}_{\mathrm{out}}H=0$。

**证明。** 若 $C=tD+(1-t)E$ 是非平凡分解，则对每个 $v\perp S$，非负数 $v^\dagger Dv,v^\dagger Ev$ 的严格凸组合为零，各自都为零。平方根给出 $Dv=Ev=0$，于是 $D-E$ 支撑在 $S$ 内；两个偏迹都是 $I_n$，所以 $H=D-E$ 满足要求。反过来，$C$ 在 $S$ 上正定。令 $\lambda_S$ 为此限制的最小特征值。若 $H\ne0$ 且 $0<\varepsilon<\lambda_S/\|H\|$，则 $C\pm\varepsilon H$ 在 $S$ 上仍正，在 $S^\perp$ 上同为零，偏迹也未改变。两个不同的可行点的中点就是 $C$。

**推论 16.2（包含给定通道的最小面）。** 包含 $C$ 的最小面是 $\{D\in\mathcal C_{n,m}:\operatorname{im} D\subseteq S\}$，其仿射方向空间为
$$
\mathcal V_S=\{H=H^\dagger:P_SHP_S=H,\ \operatorname{tr}_{\mathrm{out}}H=0\}.
\tag{16.1}
$$

**证明。** 依引理前半的同一支撑论证，这个集合是面：若某个内部线段点支撑在 $S$ 内，两端也支撑在 $S$ 内。反过来，给定该集合中的任一 $D$，在 $C$ 处沿方向 $C-D$ 延伸一点仍然可行，得到 $E=C+\varepsilon(C-D)$。这使 $C$ 成为连接 $D,E$ 的线段内点，所以凡是包含 $C$ 的面就必须包含 $D$。偏迹与支撑条件给出所有可能的仿射方向，引理后半又让每个这样的方向实际可走一小段，因此（16.1）恰是方向空间。

## 16.2 用最小 Kraus 列测试极端性

选最小 Kraus 列 $K_1,\ldots,K_r$，其中 $r=\operatorname{rank}C_\Phi$。写 $w_i=\sum_{a=1}^n e_a\otimes K_i e_a$，用 $W:\mathbb C^r\to S$ 把标准基送到这些列。由于 $C_\Phi=\sum_iw_iw_i^\dagger$ 且秩恰为 $r$，这组列独立并张成 $S$。

**定理 16.3（Kraus 乘积判据）。** 通道 $\Phi:M_n\to M_m$ 是极端点，当且仅当最小 Kraus 列的 $r^2$ 个乘积
$$
\{K_i^\dagger K_j:1\le i,j\le r\}
\tag{16.2}
$$
在复向量空间 $M_n$ 中线性独立。特别地，极端通道的 $r$ 不超过输入维数 $n$。

**证明。** 每个支撑内自伴矩阵都唯一写成 $WBW^\dagger$，其中 $B=B^\dagger$。这是因为 $W$ 到 $S$ 可逆；在 $S$ 上左右乘逆，既保持自伴性也恢复唯一的 $B$。逐项对 $w_i w_j^\dagger$ 取输出偏迹，得到
$$
\operatorname{tr}_{\mathrm{out}}(WBW^\dagger)
=\sum_{i,j} B_{ij}(K_j^\dagger K_i)^{\mathsf T}.
\tag{16.3}
$$
该转置由输入索引顺序给出：偏迹后的第 $(a,b)$ 元等于 $\langle K_j e_b,K_i e_a\rangle$。这里先允许 $B$ 是任意复矩阵。式（16.3）的映射保持取共轭转置，故一旦有非零复核向量，至少它的 Hermitian 实部 $(B+B^\dagger)/2$ 和虚部 $(B-B^\dagger)/(2i)$ 中有一项是非零自伴核向量。因而“自伴核为零”恰等价于“复核为零”。再用引理 16.1，消去（16.3）里的转置与指标交换，便得到（16.2）。最后 $\dim_\mathbb C M_n=n^2$，所以 $r^2\le n^2$。

最小 Kraus 列这一点不能略掉。将一个算符拆成两个成比例的算符所生的线性关系，可能对应的是 $WBW^\dagger=0$，并不是通道真的可以往两边改。原始矩阵判据见 [Choi 的论文](https://doi.org/10.1016/0024-3795(75)90075-0)。

**例 16.4（丢掉输入的操作仍可极端）。** 输出固定纯态 $\psi\psi^\dagger$ 的通道 $A\mapsto\operatorname{tr}(A)\psi\psi^\dagger$ 有最小 Kraus 列 $K_i=\psi e_i^\dagger$，其乘积就是矩阵单位 $e_i e_j^\dagger$，所以极端，尽管它把全部输入态送到同一点。若固定输出改为混态，可按输出态的谱权把它拆成不同的纯态制备通道，因此不是极端点。极端性并不意味着可逆。

## 习题

<div data-mb-exercise="ch16-ex01">

证明 Choi 秩一的通道必由一个等距嵌入实现，且必为极端点。给出一个从 $M_2$ 到 $M_3$ 的例子，说明等距嵌入不一定是幺正矩阵。

</div>

<div data-mb-exercise="ch16-ex02">

令 $\Phi$ 是量子位完全去相干通道，$\Phi(A)=P_0AP_0+P_1AP_1$，$P_j=|j\rangle\langle j|$。写出包含它的最小 Choi 面，并找出这个面每个边界点所对应的通道。

</div>

<div data-mb-exercise="ch16-ex03">

取第七章的弛豫通道，Kraus 算符为 $K_0=\operatorname{diag}(1,\sqrt{1-p})$、$K_1=\sqrt p\,|0\rangle\langle1|$。判定对整个 $0\le p\le1$ 是否极端；说明 $p=1$ 时结论为何不违背通道不可逆。

</div>

<div data-mb-exercise="ch16-ex04">

一个 $M_2\to M_3$ 的通道若 Choi 秩为三，证明至少有五个实线性独立的支撑内保迹扰动方向；说明为何可以同时在这么多方向上作小扰动。

</div>

<div data-mb-exercise="ch16-ex05">

恒等通道可写成 $K_1=K_2=I/\sqrt2$ 的非最小列。构造一个非零自伴矩阵 $B$ 使（16.3）为零，但直接算出 $WBW^\dagger=0$。这与极端性判据如何相容？

</div>
