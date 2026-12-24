# 第四十七章　中心单代数：两侧乘法为什么能张出全部线性算子

一个代数在自身上既能左乘，也能右乘。单独看任何一边，得到的线性算子都不多；把两种乘法复合再作线性组合，有时却能得到全部线性算子。要满足这一点，代数中不能有真双边理想，中心也必须只有底域标量。本章从简单模上的一个线性插值论证得到精确判据，再用它解释中心单性为何在扩张底域和取张量积时保持。

## 47.1 简单模上的线性插值

以下代数与线性空间均在同一域 $k$ 上，所用模有幺。先记录一个只需要标量端同态的情形。

**引理（有限维简单模的算子张成）。** 若 $V$ 是代数 $R$ 的有限维非零简单左模，且 $\operatorname{End}_R(V)=k\,\mathrm{id}_V$，则 $R$ 的作用映射满射到 $\operatorname{End}_k(V)$。

**证明。** 给定任意线性无关向量 $v_1,\ldots,v_m$，考虑子模

$$
 W=\{(r v_1,\ldots,r v_m):r\in R\}\subseteq V^m.
$$

若它是真子模，则商 $V^m/W$ 非零。有限直和 $V^m$ 半单，所有简单因子同构于 $V$，故可选一个非零的 $R$-线性映射 $V^m\to V$，且杀掉 $W$。每个坐标限制是 $V$ 的 $R$-端同态，只能是标量，因此存在不全为零的 $c_i\in k$，使此映射为 $(w_i)\mapsto\sum_i c_iw_i$。因为 $(v_i)$ 属于 $W$，便得到非平凡线性依赖，矛盾。所以 $W=V^m$。取 $v_i$ 为一组基，就能同时指定某个 $r$ 对每个基向量的作用，故得到所有线性算子。

这里不能只从“每个单向量能被送到任何一个目标”直接推出任意矩阵；对子模 $W$ 的论证保证的是**同时**指定一整组基的像。

## 47.2 代数的两侧乘法给一个包络判据

令 $A$ 是有限维非零含幺结合 $k$ 代数，$A^{\mathrm{op}}$ 是反代数；反代数中的乘法次序与 $A$ 相反。称 $A$ 为**中心单代数**，若它没有非零真双边理想，且中心 $Z(A)$ 恰为 $k1$。定义

$$
 \Phi_A:A\otimes_k A^{\mathrm{op}}\longrightarrow\operatorname{End}_k(A),\qquad
 \Phi_A(a\otimes b^{\mathrm{op}})(x)=axb.
$$

这是代数同态：复合两次时左因子正常相乘，右因子按相反顺序相乘。

**定理（包络代数判据）。** $A$ 为中心单代数，当且仅当 $\Phi_A$ 是同构。

**证明。** 正向，$A$ 在两侧乘法下的不变子空间恰为双边理想，所以作为 $A\otimes A^{\mathrm{op}}$ 模是简单的。一个同时与左右乘法交换的端同态 $T$ 由 $T(1)=z$ 唯一决定，因为 $T(a)=az=za$，且任意中心元素都给这样的 $T$。中心为 $k1$，故简单模引理说明 $\Phi_A$ 满射。两边维数同为 $(\dim_k A)^2$，所以为同构。

反向，若所有线性算子都由两侧乘法张出，任何双边理想都必须在全部线性算子下不变。这样的子空间只有零和全空间，故 $A$ 单。对 $z\in Z(A)$，乘 $z$ 的算子与全部左右乘交换，也就与全部线性算子交换，只能是标量；在单位元评价给 $z\in k1$。于是 $A$ 中心单。

## 47.3 扩张底域不会破坏判据

**定理（扩张与张量积）。** 若 $A,B$ 都是中心单 $k$ 代数、$K/k$ 是任意域扩张，则 $A_K=A\otimes_kK$ 是中心单 $K$ 代数，且 $A\otimes_k B$ 是中心单 $k$ 代数。

**证明。** 取有限基可见，$\Phi_A$ 张上 $K$ 后就是 $\Phi_{A_K}$，因为 $A$ 的全体线性算子扩张标量后成为 $A_K$ 的全体 $K$-线性算子。于是同构保持，包络判据给出第一项。对张量积，交换包络中两组无关因子的次序，有

$$
 (A\otimes B)\otimes(A\otimes B)^{\mathrm{op}}
 \simeq (A\otimes A^{\mathrm{op}})\otimes(B\otimes B^{\mathrm{op}}).
$$

两个包络同构的张量，再与 $\operatorname{End}_k(A)\otimes\operatorname{End}_k(B)\simeq\operatorname{End}_k(A\otimes B)$ 复合，正是 $\Phi_{A\otimes B}$。最后这个线性算子同构可由两份矩阵单位相张验证。故包络判据也给出张量积结果。

**推论（代数闭扩张后成为矩阵代数）。** 若 $A$ 中心单，则存在整数 $r\ge1$，使 $A_{\bar k}\simeq M_r(\bar k)$，且 $\dim_k A=r^2$。称 $r$ 为 $A$ 的次数。

**证明。** 扩张后仍中心单，故由[半单代数的矩阵块定理](04_semisimple_modules_and_matrix_blocks.md)，它是某有限维除环 $D$ 上的全矩阵代数。对 $D$ 中任一元素，它满足一个系数在 $\bar k$ 的非零多项式；把多项式分解为线性因子后在该元素上评价。因 $D$ 不含零因子，至少一个线性因子为零，所以该元素在底域内。于是 $D=\bar k$，比较维数即得。

## 习题

<div data-mb-exercise="ch47-ex01">

当 $A=M_n(k)$，说明 $\Phi_A(E_{ab}\otimes E_{cd}^{\mathrm{op}})$ 在矩阵单位基上怎样作用。用它直接重获包络同构。

</div>

<div data-mb-exercise="ch47-ex02">

令 $A=k\times k$。求两侧乘法张成的线性算子空间的维数，指出为何 $\Phi_A$ 不能是同构。

</div>

<div data-mb-exercise="ch47-ex03">

把 $\mathbb C$ 看成实代数。它是否为单代数、中心单代数？求其两侧乘法张成的实算子空间的维数。

</div>

<div data-mb-exercise="ch47-ex04">

说明实四元数代数 $\mathbb H$ 为中心单代数，并求 $\mathbb H\otimes_{\mathbb R}\mathbb H^{\mathrm{op}}$ 与 $\mathbb H\otimes_{\mathbb R}\mathbb C$ 的矩阵形式。

</div>

<div data-mb-exercise="ch47-ex05">

证明中心单代数 $A,B$ 的次数满足 $\deg(A\otimes B)=\deg(A)\deg(B)$，并用本章第四题的实四元数代数求 $\deg(\mathbb H\otimes_{\mathbb R}M_3(\mathbb R))$。

</div>

[查看本章题解](SOLUTIONS.md#第四十七章)
