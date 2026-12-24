# 第二十四章　度量图 Jacobian 的体积与生成树补集

一个度量图上的每条环都对应一份周期；沿不同周期叠加，就得到一个平坦环面。环面的体积此时由周期基的 Gram 行列式给出，但我们不必把某棵生成树当成几何上优先的树。将行列式按边分开以后，只留下“删去这些边仍是一棵生成树”的项；每个项的贡献是树以外边的长度积。这也解释了为什么环面体积并不按图的总边长简单缩放。

## 24.1 体积取决于整数环流格

沿用[第十六章](16_metric_graph_divisors_and_abel_jacobi_theorem.md)的约定：$\Gamma$ 是有限连通度量图，允许重边和自环，各边长度 $\ell_e>0$。给边任选方向，$\partial:\mathbb R^E\to\mathbb R^V$ 为端点差。$H=\ker\partial$ 是实环流空间，$\Lambda=H\cap\mathbb Z^E$ 为整数环流格，$g=|E|-|V|+1$。令 $R_\ell=\operatorname{diag}(\ell_e)$，边空间的内积是 $\langle x,y\rangle_\ell=x^{\mathsf T}R_\ell y$。本文的 Jacobian 明确取为这个度量下的 $H/\Lambda$，不取其对偶环面。

给定 $\Lambda$ 的一组整数基，把基向量放成 $|E|\times g$ 矩阵 $C$ 的列。记
$$
M_\ell=C^{\mathsf T}R_\ell C,\qquad Z_\Gamma(\ell)=\det M_\ell .
\tag{24.1}
$$
由于各边长度正，$M_\ell$ 正定。平行多面体的体积平方是 Gram 行列式，故 Jacobian 的平坦体积是 $\sqrt{Z_\Gamma(\ell)}$。若换用另一组整数基，变更矩阵属于 $\mathrm{GL}_g(\mathbb Z)$，行列式为正负一；将其乘在 Gram 矩阵两侧不改行列式。若 $g=0$，采用空行列式为一、零维点的体积为一的约定。

一棵生成树可用来做实际计算：对每条非树边，将其与树上从终点返回起点的路径相加，得到整数环流。非树边系数可以自由指定为整数，而所有非树边系数为零的环流支撑在树上，删叶逐次迫使环流为零；故这些基本环是整数基。自环本身是一条非树边，不需要返回路径。

## 24.2 展开行列式后，只数生成树的补集

**定理 24.1（环流格的加权树公式）。** 令 $\mathcal T(\Gamma)$ 为图模型的生成树集合，视为边标号的子集。则
$$
Z_\Gamma(\ell)
=\sum_{T\in\mathcal T(\Gamma)}\prod_{e\notin T}\ell_e.
\tag{24.2}
$$

**证明。** 对边集 $I\subset E$、$|I|=g$，记 $C_I$ 为取对应行的方阵。Cauchy–Binet 公式应用于 $R_\ell^{1/2}C$，给
$$
\det(C^{\mathsf T}R_\ell C)
=\sum_{|I|=g}(\det C_I)^2\prod_{e\in I}\ell_e.
$$
若 $E\setminus I$ 是生成树，限制环流到 $I$ 的系数，按上节的基本环构造给从 $\Lambda$ 到 $\mathbb Z^I$ 的整数同构。它在所选格基上的矩阵就是 $C_I$，故行列式是正负一。

若 $E\setminus I$ 不是生成树，则它虽有恰好 $|V|-1$ 条边，却一定含一个环：若无环，它是森林，其边数等于顶点数减去连通分量数，于是应只有一个分量，即为生成树。取那个环的非零环流，便得到在 $I$ 上限制为零的向量，故 $\det C_I=0$。因此留下的项恰好是生成树补集的长度积，各自系数一。

树公式的长度在**补集**内。若改用电导 $c_e=1/\ell_e$，则也可写作
$$
Z_\Gamma(\ell)=\left(\prod_{e\in E}\ell_e\right)
\sum_{T\in\mathcal T(\Gamma)}\prod_{e\in T}c_e .
$$
这给出与通常电导加权树和的精确换算。对所有长度均为一的图，生成树数量等于体积的**平方**，不是体积本身。关于图 Jacobian 的带权构造与环流投影，可对照 [Baker 与 Faber 的原始论文](https://arxiv.org/abs/0905.1679)。

## 24.3 细分不改变它，整数长度时又有一个群的读法

**推论 24.2（细分不变与对偶格）。** 把一条边细分为若干条正长度之和等于原来的子边，不改变 $Z_\Gamma$。若所有长度都是整数，则含对偶格
$$
\Lambda^\#=\{h\in H:\langle h,\Lambda\rangle_\ell\subseteq\mathbb Z\}
$$
的商 $\Lambda^\#/\Lambda$ 是有限群，与 $\mathbb Z^g/M_\ell\mathbb Z^g$ 同构，故其阶为 $Z_\Gamma$。

**证明。** 对边的子路径统一取向。环流在新增的二度顶点处满足流入等于流出，于是该路径各子边的流量都相同。将原边的一个流量复制到各子边给实环流空间的双射，也给整数格的双射；子边上平方能量加总恰还原原边能量，所以这还是度量等距，保持 Gram 行列式。

整数长度时，两个整数环流的内积仍为整数，因而 $\Lambda\subseteq\Lambda^\#$。在所选基的坐标中，$\Lambda$ 是 $\mathbb Z^g$，$\Lambda^\#$ 是 $M_\ell^{-1}\mathbb Z^g$，因为与每个基向量配对就是读 $M_\ell x$ 的各坐标。乘上 $M_\ell$ 即得所述群同构；整数非奇异矩阵的像格在 $\mathbb Z^g$ 中的指数为其绝对行列式（例如由 Smith 标准形可见）。一般实长度不保证两个格有这种包含关系，不能用一个有限群的阶来解释任意实数体积平方。

## 习题

<div data-mb-exercise="ch24-ex01">

两个顶点之间只有一条长 $t$ 的边，每个顶点分别带一个自环，环长 $a,b$。直接写 Gram 阵并用树公式核对体积平方。哪条边的长度完全无关？

</div>

<div data-mb-exercise="ch24-ex02">

两个顶点之间有三条平行边，长度依次为 $1,2,3$。以第一条边为生成树，写出一组环流格基，分别由 Gram 行列式与树公式求 Jacobian 体积。

</div>

<div data-mb-exercise="ch24-ex03">

在三条**等长且长度均一**的平行边模型上，求 $\Lambda^\#/\Lambda$ 的群结构，而不只求其阶。说明这个阶与环面体积的关系。

</div>

<div data-mb-exercise="ch24-ex04">

三条平行边长为 $a,b,c$。将第一条细分为长 $s,t$ 的两条子边，$s+t=a$。直接枚举细分图的补树项，核对细分前后的体积平方。

</div>

<div data-mb-exercise="ch24-ex05">

将周长 $L$ 的圆与三条平行边长为 $a,b,c$ 的图在一个顶点粘合。证明环面体积是两个体积的积，给出显式值；若将所有长度统一乘 $q>0$，体积乘多少？

</div>
