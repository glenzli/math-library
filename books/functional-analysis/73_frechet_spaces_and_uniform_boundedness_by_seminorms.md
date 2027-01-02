# 第七十三章　Fréchet 空间与一致有界原理

光滑函数的自然收敛方式通常要求在每个紧区间上，各阶导数分别一致收敛。该拓扑可由一列半范数描述，却未必可由单一范数诱导。本章建立可数半范数诱导的完备度量，并证明 Fréchet 空间上的一致有界原理及其对光滑函数空间的应用。

## 73.1 可数半范数诱导的度量与完备性

设 $E$ 是实或复线性空间，$p_1\le p_2\le\cdots$ 是一列半范数。假设对每个非零 $x$，存在指标满足 $p_j(x)>0$，即该半范数族分离点。定义
$$
               d(x,y)=\sum_{j\ge1}2^{-j}\min(1,p_j(x-y)).
 \tag{73.1}
$$
由半范数的次可加性及 $\min(1,a+b)\le\min(1,a)+\min(1,b)$（$a,b\ge0$），式（73.1）满足三角不等式；结合分点性、半范数对称性及差变量形式可知 $d$ 为平移不变的度量。对任意序列，$d(x_n,x)\to0$ 当且仅当对每个 $j$ 有 $p_j(x_n-x)\to0$：前一方向逐项估计，反向先控制级数尾项，再控制有限多个半范数。同一论证给出 $d$-Cauchy 与逐半范数 Cauchy 的等价性。由于半范数递增，零点邻域基可取 $\{x:p_j(x)<\delta\}$（$\delta>0$）。这些球是凸集；加法连续由次可加性得到，数乘连续由 $p_j(\lambda x-\lambda_0 x_0)\le|\lambda|p_j(x-x_0)+|\lambda-\lambda_0|p_j(x_0)$ 得到。因此这是 Hausdorff 局部凸可度量拓扑。若 $d$ 完备，便得到 **Fréchet 空间**。任意可数分点半范数族取前 $j$ 个的最大值可化为递增半范数列而不改变拓扑。

**例 73.1（光滑函数）。** 在 $C^\infty(\mathbb R)$ 上令
$$
                  p_j(f)=\max_{0\le k\le j}\ \sup_{|x|\le j}|f^{(k)}(x)|.
 \tag{73.2}
$$
设函数列 $(f_n)$ 在每个半范数下均为 Cauchy 列。各阶导数在每个紧区间上一致收敛，且不同紧区间上的极限相容，从而得到连续函数 $g_k$。对任意 $a,b\in\mathbb R$，在
$$
               f_n^{(k)}(b)-f_n^{(k)}(a)=\int_a^b f_n^{(k+1)}(t)\,dt
$$
两端取极限，得到 $g_k(b)-g_k(a)=\int_a^b g_{k+1}(t)\,dt$。由 $g_{k+1}$ 连续及微积分基本定理知 $g_k'=g_{k+1}$。因此 $g_0$ 光滑，各阶导数为 $g_k$，且原序列在每个 $p_j$ 下收敛到 $g_0$，故度量完备。该拓扑不能由范数诱导：任一零点邻域包含某个半范数球 $\{f:p_j(f)<\delta\}$，该球包含任意支撑在 $[-j,j]$ 外的非零紧支撑光滑函数的所有标量倍数；而范数的开单位球不包含任何非零一维线性子空间。

## 73.2 Fréchet 空间上的一致有界原理

**定理 73.2（Fréchet 空间中的一致有界原理）。** 设 $E$ 为上述 Fréchet 空间，$Y$ 为赋范空间，$(T_\alpha)$ 为从 $E$ 到 $Y$ 的连续线性算子族。若每个 $x\in E$ 都满足 $\sup_\alpha\|T_\alpha x\|<\infty$，则存在 $j$ 和 $C<\infty$，使
$$
                        \sup_\alpha\|T_\alpha x\|\le C p_j(x)
                       \qquad(x\in E).
 \tag{73.3}
$$

**证明。** 对整数 $m\ge1$，令 $A_m=\{x:\sup_\alpha\|T_\alpha x\|\le m\}$。由各算子的连续性，$A_m=\bigcap_\alpha\{x:\|T_\alpha x\|\le m\}$ 为闭集；由逐点有界性，$\bigcup_{m\ge1}A_m=E$。应用 [第七章](07_baire_category_and_uniform_boundedness.md) 的 Baire 定理，得某个 $A_m$ 内部非空。取内部点 $x_0$，选 $j$ 与 $\delta>0$ 使 $x_0+\{p_j<\delta\}\subset A_m$。若 $p_j(h)<\delta$，则对任意 $\alpha$，$\|T_\alpha h\|=\|T_\alpha(x_0+h)-T_\alpha x_0\|\le2m$，故 $\sup_\alpha\|T_\alpha h\|\le2m$。

若 $p_j(x)>0$，令 $h=\lambda x$，对 $0<\lambda<\delta/p_j(x)$ 成立 $\lambda\sup_\alpha\|T_\alpha x\|\le2m$。令 $\lambda$ 趋于该区间的右端点，即可取 $C=2m/\delta$。若 $p_j(x)=0$，对任意正数 $\lambda$ 仍有上述估计，故所有 $T_\alpha x=0$。因此即使控制半范数具有非零核，所得估计仍对全空间成立。

若目标空间 $F$ 的拓扑由递增半范数族 $(q_k)$ 确定，且所有 $T_\alpha:E\to F$ 均连续线性，并对任意 $x\in E$ 与 $k$ 有 $\sup_\alpha q_k(T_\alpha x)<\infty$，则对固定 $k$ 以 $q_k(T_\alpha x)$ 代替原证明中的范数重复论证（只用连续性、齐次性和次可加性），可得存在 $j(k)$ 与 $C_k<\infty$，使 $\sup_\alpha q_k(T_\alpha x)\le C_kp_{j(k)}(x)$ 对全体 $x$ 成立。不要求同一输入半范数控制输出的所有半范数。

## 73.3 光滑函数空间上的一致半范数估计

对式（73.2）的空间，式（73.3）控制的不是「所有导数的最大值」，而只是较大有限区间内的有限阶导数。例如对 $0<|h|\le1$，线性泛函 $T_h f=(f(h)-f(0))/h$ 由中值积分有 $|T_h f|\le p_1(f)$，且对每个 $f$ 趋于 $f'(0)$。若更一般的一列连续线性泛函逐点收敛，一致有界原理也给出一个共同的有限半范数界，取极限后仍然有效。因此逐点得到的极限泛函确实连续，不必重新为每个输入猜测一个阶数。

## 习题

<div data-mb-exercise="ch73-ex01">

**73.1** 给全部实数列空间 $\mathbb R^{\mathbb N}$ 赋半范数 $p_j(x)=\max_{1\le k\le j}|x_k|$。证明它是 Fréchet 空间，但其拓扑不能由一个范数给出。

</div>

<div data-mb-exercise="ch73-ex02">

**73.2** 在 $C^\infty(\mathbb R)$ 中，令 $f_n(x)=n^{-2}\sin(nx)$。证明它及其一阶导数在任意紧区间上一致趋零，但并不在式（73.2）的拓扑中收敛。

</div>

<div data-mb-exercise="ch73-ex03">

**73.3** 在式（73.2）的空间上，令 $T_n f=f(x_n)$。证明这一族逐点有界，当且仅当实数序列 $(x_n)$ 有界。分别选取适当的测试函数及半范数证明两个方向。

</div>

<div data-mb-exercise="ch73-ex04">

**73.4** 设 $(T_n)$ 是 $C^\infty(\mathbb R)$ 上连续线性泛函，且 $T_n f$ 对每个 $f$ 收敛。证明极限 $T$ 连续。进一步证明存在同一个有限区间 $[-j,j]$，使任一在该区间的某个邻域内恒为零的 $f$ 均被每个 $T_n$ 及 $T$ 映为零。

</div>

<div data-mb-exercise="ch73-ex05">

**73.5** 设 $D:C^\infty(\mathbb R)\to C^\infty(\mathbb R)$ 为求导。用式（73.2）证明 $D$ 连续。证明一般不能以 $p_j$ 控制 $p_j(Df)$，从而说明求导估计中提高微分阶数的必要性。

</div>

[本章习题解答](SOLUTIONS.md#第七十三章)
