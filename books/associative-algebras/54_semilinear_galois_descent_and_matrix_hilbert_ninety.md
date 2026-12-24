# 第五十四章　半线性 Galois 下降与矩阵 Hilbert 90：怎样找回底域的固定基

在相对 Brauer 群的证明里，我们遇到了一种半线性算子，它的完整 Galois 周期不是必然恒等，而会出现一个底域标量。若这个障碍能用域范数消除，是否就能直接找到一组被半线性算子固定的基，从而将所有固定矩阵看成底域矩阵？答案是肯定的，其一般形式就是有限 Galois 下降与矩阵 Hilbert 90。本章将从不同域自同构的线性独立性出发，构造并证明固定空间张成以及固定基定理，且无须预设扩张次数在底域中可逆。这使我们能够在正特征下也使用求和投影式的构造，还能从固定基直接验证循环相对 Brauer 群中的范数障碍。

## 54.1 不同域自同构的线性独立性

**引理（Artin 自同构线性独立性）。** 给定域 $L$ 及有限个彼此不同的域自同构 $\sigma_1,\ldots,\sigma_s$。视它们为从 $L$ 到 $L$ 的函数，则它们在 $L$ 上线性独立。也就是说，若
$$
 \sum_{i=1}^s c_i\sigma_i(x)=0\qquad\text{对所有 }x\in L,
$$
其中 $c_i\in L$，则所有 $c_i=0$。

**证明。** 若存在反例，在所有非零关系中选非零系数最少的一条。非零系数个数不能为一，因为取 $x=1$ 则唯一系数必须为零。因此可将指标重新排列，使 $c_1,c_2\ne0$。因 $\sigma_1,\sigma_2$ 不同，存在 $y\in L$ 使 $\sigma_1(y)\ne\sigma_2(y)$。把关系分别用于 $xy$ 和 $x$，后一式乘以 $\sigma_1(y)$ 后两式相减，得到
$$
 \sum_i c_i\big(\sigma_i(y)-\sigma_1(y)\big)\sigma_i(x)=0
 \qquad(x\in L).
$$
第一个系数变为零，而第二个仍非零，且没有产生原先为零的新系数。这是一条非零、非零系数更少的关系，矛盾。故引理成立。

## 54.2 半线性作用的固定基定理

设 $L/k$ 为有限 Galois 扩张，Galois 群为 $\Gamma$，$V$ 是有限维左 $L$ 向量空间。一个 $V$ 上的**半线性 Galois 作用**是一族加法双射 $U_g:V\to V$（$g\in\Gamma$），满足
$$
 U_g(lv)=g(l)U_g(v),\qquad U_gU_h=U_{gh},\qquad U_1=I.
$$
群复合约定为 $(gh)(l)=g(h(l))$。定义固定空间
$$
 V^\Gamma=\{v:U_g(v)=v\text{ 对所有 }g\in\Gamma\}.
$$
这是 $k$ 向量空间，但一般不是 $L$ 向量子空间。

**定理（有限 Galois 向量空间下降）。** 自然映射
$$
 L\otimes_k V^\Gamma\longrightarrow V,\qquad l\otimes v\longmapsto lv
$$
为 $L$ 线性同构。特别地，$V$ 存在一组 $L$ 基由 Galois 固定向量组成，且这些向量也构成 $V^\Gamma$ 的 $k$ 基。

**证明。** 对 $v\in V$ 与 $\lambda\in L$，定义求和
$$
 T(\lambda v)=\sum_{g\in\Gamma} U_g(\lambda v).
$$
对任意 $h\in\Gamma$，$U_h$ 把和式中的 $U_g$ 重排为 $U_{hg}$，故 $T(\lambda v)\in V^\Gamma$。注意这里不除以 $|\Gamma|$；即使扩张次数在 $k$ 中为零，构造仍成立。

先证明全部固定向量在 $L$ 上张成 $V$。否则其 $L$ 线性张成子空间是真子空间，存在非零 $L$ 线性泛函 $\ell:V\to L$ 在其上恒为零。对任意 $v\in V,\lambda\in L$，由于 $T(\lambda v)$ 固定，
$$
 0=\ell(T(\lambda v))
  =\sum_{g\in\Gamma} g(\lambda)\ell(U_g(v)).
$$
把 $v$ 固定并让 $\lambda$ 遍历 $L$，Artin 线性独立性引理迫使每个系数 $\ell(U_g(v))=0$。特别取 $g=1$ 得 $\ell(v)=0$ 对所有 $v$ 都成立，与非零泛函矛盾。故张成结论成立。

从固定向量集中选一组 $L$ 基 $v_1,\ldots,v_m$。若 $v=\sum_j l_jv_j$ 本身也固定，则对每个 $g$，
$$
 v=U_g(v)=\sum_j g(l_j)v_j.
$$
基唯一性说明各 $l_j$ 均被 $\Gamma$ 固定，故 $l_j\in k$。反之这组基的任何 $k$ 线性组合当然固定。因此 $v_j$ 同时是 $V^\Gamma$ 的一组 $k$ 基。自然映射把 $1\otimes v_j$ 这一组 $L$ 基送到 $v_j$，就是所证同构。

该结论还给出固定向量子空间上的算子下降。若 $X$ 为 $V$ 的 $L$ 线性算子且与所有 $U_g$ 交换，则它保持 $V^\Gamma$；以固定基表示时，其矩阵各列由 $k$ 系数组成。反方向，任意 $V^\Gamma$ 的 $k$ 线性算子都唯一按 $L$ 线性延伸至 $V$，并与所有 $U_g$ 交换。因此
$$
 \operatorname{End}_L(V)^\Gamma\simeq \operatorname{End}_k(V^\Gamma),
$$
左侧固定代数是关于 $X\mapsto U_g X U_g^{-1}$ 的固定元。

## 54.3 矩阵 Hilbert 90 与循环障碍的计算

**定理（矩阵 Hilbert 90）。** 设 $P_g\in\operatorname{GL}_m(L)$ 满足
$$
 P_{gh}=P_g\,g(P_h),\qquad P_1=I_m,
$$
其中域自同构逐项作用在矩阵上。则存在 $Q\in\operatorname{GL}_m(L)$ 使
$$
 \boxed{P_g=Q\,g(Q)^{-1}\qquad(g\in\Gamma).}
$$

**证明。** 在 $V=L^m$ 上定义 $U_g(v)=P_g g(v)$，给定条件恰保证半线性与群作用相容。取上一节给出的一组固定 $L$ 基，以其列向量组成矩阵 $Q$。因为每列都固定，有 $P_g g(Q)=Q$，即为结论。反过来任取可逆矩阵 $Q$，令 $P_g=Q g(Q)^{-1}$，则
$P_g g(P_h)=Q g(Q)^{-1}g(Q)(gh)(Q)^{-1}=P_{gh}$，因此反向也成立。

在循环扩张情形，只需一个矩阵 $P$ 满足
$$
 P\,\sigma(P)\cdots\sigma^{n-1}(P)=I_m .
$$
此时 $U=P\sigma_0$ 的 $n$ 次幂为恒等，定义 $U_{\sigma^j}=U^j$ 给 Galois 群的半线性作用，于是可取 $P=Q\sigma(Q)^{-1}$。特别 $m=1$ 时即得到通常的 Hilbert 90 范数一元形式：若 $c\in L^\times$ 且 $N(c)=1$，则 $c=q/\sigma(q)$ 对某个 $q\in L^\times$ 成立。

回到[上一章的相对 Brauer 群构造](53_relative_brauer_group_for_cyclic_extensions.md)。其半线性算子满足 $U^n=aI_m$，但尚未必给实际 Galois 作用。若 $a$ 为域范数，即 $a=N(b)$，则重新标度 $U'=b^{-1}U$ 有
$$
 (U')^n=N(b^{-1})a I_m=I_m.
$$
而用标量重新标度不改变 $U X U^{-1}$ 对矩阵的共轭作用。于是固定矩阵代数经过固定基定理变成 $\operatorname{End}_k(V^\Gamma)\simeq M_m(k)$，给原中心单代数的另一种分裂证明。反之若原代数已经分裂，上章参数范数判据表明 $a$ 必为范数。这里矩阵 Hilbert 90 把「范数无障碍」变成了实际固定基，而不只是 Brauer 类的同构论证。

**具体计算。** 对 $L=\mathbb C,k=\mathbb R$，令
$$
 P=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
$P\overline P=I_2$，因此 $U(v)=P\overline v$ 为半线性 Galois 作用。可以直接找两列固定向量 $(1,1)^{\mathsf T},(i,-i)^{\mathsf T}$，令
$$
 Q=\begin{pmatrix}1&i\\1&-i\end{pmatrix}.
$$
它的行列式为 $-2i\ne0$，而 $P\overline Q=Q$，故 $P=Q\overline Q^{-1}$。该固定基将 $X\mapsto P\overline X P^{-1}$ 的固定矩阵代数识别为实矩阵代数 $M_2(\mathbb R)$。对比上一章中平方为负单位的半线性算子：其周期标量为 $-1$，不是复范数，因而不能用同样的方法缩放成周期为二的作用。

## 习题

<div data-mb-exercise="ch54-ex01">

证明在一个 $k$ 线性无关的固定向量组中，任何最短的非平凡 $L$ 线性关系可以归一化为其中一个系数为一；利用半线性作用逐项比较，直接说明实际上不存在这样的关系。

</div>

<div data-mb-exercise="ch54-ex02">

给定 $L=\mathbb F_{2^2}$ 且 $k=\mathbb F_2$，令 $\Gamma$ 作用在 $V=L$ 上为域自同构本身。计算 $T(1)=\sum_{g\in\Gamma}g(1)$，以及对满足 $\alpha^2+\alpha+1=0$ 的 $\alpha$ 计算 $T(\alpha)$。说明扩张次数等于零并不妨碍固定向量张成。

</div>

<div data-mb-exercise="ch54-ex03">

在 $L=\mathbb C,k=\mathbb R$ 中取 $P=\operatorname{diag}(i,-1)$，验证 $P\overline P=I$，再找一个可逆对角矩阵 $Q$ 使 $P=Q\overline Q^{-1}$。

</div>

<div data-mb-exercise="ch54-ex04">

给定二次循环扩张 $L/k$ 及某个 $\sigma$ 半线性可逆算子 $U$ 满足 $U^2=aI$。若 $a=b\sigma(b)$，明确构造周期二的半线性算子，并说明其固定向量空间的 $k$ 维数等于原向量空间的 $L$ 维数。

</div>

<div data-mb-exercise="ch54-ex05">

证明若 $Q,Q'\in\operatorname{GL}_m(L)$ 都满足 $P_g=Q g(Q)^{-1}=Q'g(Q')^{-1}$，则 $Q^{-1}Q'$ 的每个条目在 $k$ 中；反之给 $Q$ 右乘任意 $\operatorname{GL}_m(k)$ 矩阵，仍满足同一组矩阵 Hilbert 90 方程。

</div>
