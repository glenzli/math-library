# 第二十七章　让顶次迹沿多条方程逐次下降

对一个超曲面，乘方程的映射单射，使得顶次上同调的核与分次商对偶。若有多条方程，不能只把各次数写进同一个公式：需要保证每一步在上一条方程的商中仍非零因子。正则序列正好给出这项保证；因此可以逐次下降，每一步都保留配对和乘法的联系。这个做法不仅给出顶次群的维数，也指定了如何用同一个乘积取迹来计算配对。

## 27.1　正则序列提供一串短正合列

设 $S=k[T_0,\ldots,T_n]$，取齐次正则序列 $f_1,\ldots,f_c$，次数 $a_1,\ldots,a_c\ge1$，并假设 $1\le c\le n-1$。这里正则要求逐步在 $S/(f_1,\ldots,f_{j-1})$ 中乘 $f_j$ 单射，且最终理想是真理想。置
$$
R_j=S/(f_1,\ldots,f_j),\qquad X_j=\operatorname{Proj}R_j,\qquad
n_j=n-j,\qquad w_j=a_1+\cdots+a_j-n-1 .
$$
约定 $R_0=S$，$X_0=\mathbf P^n_k$，$w_0=-n-1$。$n_j$ 是剩下的预期维数，本章直接计算其顶次上同调。对 $X_j$ 在 $X_{j-1}$ 中的闭嵌入记为 $i_j$。分次单射局部化后再取相应次数仍单射，故
$$
0\to\mathcal O_{X_{j-1}}(d-a_j)\xrightarrow{f_j}\mathcal O_{X_{j-1}}(d)
\to (i_j)_*\mathcal O_{X_j}(d)\to0 .
\tag{27.1}
$$
不能用两个独立定义方程的数量代替这个单射条件。例如 $T_0^2,T_0T_1$ 都是二次式，但在模第一条后，$T_0$ 是一个非零且被第二条杀死的元素。

## 27.2　降阶归纳给出上同调和它的对偶

**定理 27.1（完全交的扭层对偶）。** 对 $0\le j\le c$ 和任意整数 $d$，有
$$
H^0(X_j,\mathcal O_{X_j}(d))=(R_j)_d,\qquad
H^p(X_j,\mathcal O_{X_j}(d))=0\quad(0<p<n_j\text{ 或 }p>n_j).
$$
由 (27.1) 在特定扭数 $w_j$ 的连接映射，可以逐步定义同构
$$
\operatorname{Tr}_j:H^{n_j}(X_j,\mathcal O_{X_j}(w_j))\longrightarrow k,
\qquad \operatorname{Tr}_j=\operatorname{Tr}_{j-1}\circ\partial_{w_j}
$$
（$\operatorname{Tr}_0$ 是第23章的 Laurent 迹）。乘积再取 $\operatorname{Tr}_j$ 给完美配对
$$
(R_j)_{w_j-d}\times H^{n_j}(X_j,\mathcal O_{X_j}(d))\longrightarrow k .
\tag{27.2}
$$

**证明。** 射影空间上已证 $j=0$。设对 $X_{j-1}$ 成立；令 $N=n_{j-1}=n_j+1\ge2$。由第一阶消失，(27.1) 的截面序列给次数 $d$ 的分次商，即 $(R_j)_d$。由中间消失，$0<p<N-1$ 的群都为零。长正合列表明
$$
H^{N-1}(X_j,\mathcal O(d))
 \xrightarrow[\sim]{\partial_d}
 \ker\!\left(H^N(X_{j-1},\mathcal O(d-a_j))\xrightarrow{f_j}
              H^N(X_{j-1},\mathcal O(d))\right).
$$
用上一层的乘积配对，该核的对偶是
$$
(R_{j-1})_{w_j-d}\big/ f_j (R_{j-1})_{w_{j-1}-d}
=(R_j)_{w_j-d}.
$$
理由与超曲面相同，移到配对的另一侧仍是乘 $f_j$；这是已知单射，所以顶次群之间的乘法是满射，$X_j$ 在 $N$ 次及以上的群为零。取 $d=w_j$ 时，上式核右侧的目标群对偶为 $(R_{j-1})_{-a_j}=0$，故该连接映射为同构，给出 $\operatorname{Tr}_j$。对零次截面先选上一层的截面提升，再用乘法构造两条短正合列间的态射。连接映射自然性说明 $\operatorname{Tr}_j$ 计算出的乘积恰是核与余核的对偶；提升的差是 $f_j$ 的倍数，读出对核没有贡献。于是它就是 (27.2)，归纳完成。$\square$

这个证明用选定顺序的方程来构造迹；没有把迹的归一化当作脱离这些选择的一个无条件等式。也没有调用一般光滑射影概形的 Serre 对偶：在这里，只需要射影空间的配对、乘方程的正合性、以及有限维线性代数。

## 27.3　光滑时的伴随与两个例子

若 $X_c$ 在每个仿射图上的方程 Jacobian 具有满行秩 $c$，则 $\Omega^1_{X_c/k}$ 局部自由且秩 $n-c$。具体说，各局部方程的微分生成环境微分限制到 $\Omega^1_{X_c/k}$ 的核；在一个可逆的 $c$ 阶子式所在的开集上，这 $c$ 个微分给核的基，且可补成环境微分的基。切换图时第 $j$ 个方程的微分按该方程的次数变换（含方程本身的一项限制到 $X_c$ 后为零）。故有短正合列
$$
0\longrightarrow\bigoplus_{j=1}^c\mathcal O_{X_c}(-a_j)
\longrightarrow \Omega^1_{P/k}|_{X_c}
\longrightarrow\Omega^1_{X_c/k}\longrightarrow0 .
$$
Jacobian 的条件使这里处处对应光滑情形；重要的是把这个条件与仅给出 (27.1) 的正则条件分开。取行列式得到 $\omega_{X_c}=\bigwedge^{n-c}\Omega^1_{X_c/k}\cong\mathcal O_{X_c}(w_c)$。一般余法列参见 [Stacks Project, Tag 06BB](https://stacks.math.columbia.edu/tag/06BB)。

例如在 $\mathbf P_k^3$ 中，$(2,3)$ 完全交有 $w_c=1$。由 (27.2) 得 $H^1(X_c,\mathcal O)^\vee=H^0(X_c,\mathcal O(1))=k^4$，因为二次、三次方程没有一次齐次关系。因此其算术亏格为四；若光滑，典范线丛就是嵌入用的 $\mathcal O(1)$。

在 $\mathbf P_k^4$ 中，$(2,3)$ 完全交的 $w_c=0$。它的 $H^0(\mathcal O)$ 为 $k$，$H^1(\mathcal O(d))$ 对每个整数扭数都为零，$H^2(\mathcal O)$ 与 $k$ 完美配对；若光滑，典范线丛为平凡。这些上同调性质是逐方程的配对所给出的，不依赖只看 Euler 示性数来猜测哪个群非零。

## 习题

[查看本章题解](SOLUTIONS.md#第二十七章)

<div data-mb-exercise="ch27-ex01">

**练习 27.1。** 在 $\mathbf P_k^5$ 中，用三条二次正则方程定义 $X$。求 $H^0(X,\mathcal O_X(1))$、$H^0(X,\mathcal O_X(2))$ 的维数，再求 $H^2(X,\mathcal O_X(d))$ 在 $d=0,-1,-2$ 时的维数。若 Jacobian 满行秩，写出典范线丛。

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2。** 设 $X\subset\mathbf P^3_k$ 为 $(2,3)$ 完全交。求扭数 $d=-1,0,1,2$ 的零阶和一阶上同调维数，逐项核对 Euler 多项式 $6d-3$。

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3。** 在四变量分次环中取 $T_0^2,T_0T_1$ 两个二次式。指出第二次乘法的核包含什么，再从幸存的单项式数出商环在 $d\ge1$ 的维数。解释为什么所得多项式不同于 $(2,2)$ 完全交的 $4d$。

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4。** 在 $\mathbf P^3_k$ 中取 $X=V(T_0^2,T_1^2)$，按此顺序定义 $\operatorname{Tr}_2$。用标准有序覆盖和删指标的交错微分，在 $U_2\cap U_3$ 取一阶 Čech 上链 $T_0T_1/(T_2T_3)$、其余分量取零。证明它在 $X$ 上是余循环，逐次抬升、取微分并除以相应方程，求出其迹。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5。** 仿射三维空间中的光滑曲线在一片开集上由 $f=g=0$ 给出。若 $J=f_xg_y-f_yg_x$ 可逆，验证典范微分的局部表达为 $dz/J$：其与两条方程微分的外积应给环境体积形式。改用适合 $(x,z)$ 的可逆子式时，写出相同微分在 $y$ 坐标下的公式并说明符号。

</div>
