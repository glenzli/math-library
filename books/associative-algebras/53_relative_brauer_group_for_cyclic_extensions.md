# 第五十三章　循环扩张的相对 Brauer 群：范数商群何时已经分类全部分裂类

前两章证明了固定循环域扩张所产生的中心单代数由底域参数的范数陪集分类，这些代数都被该扩张分裂。然而此时仍有缺口：某个中心单代数在扩张之后成为矩阵代数，并不能立即看出原来就是循环代数的矩阵放大。为了补上这一方向，我们在分裂矩阵代数上考察 Galois 生成元的半线性作用。通过 Skolem–Noether 定理，可以把这个作用写成由某个可逆矩阵修正的坐标 Galois 作用；对它迭代一个完整周期，会留下底域中的一个非零标量。这个标量正好充当循环代数的参数，而交换作用给出原代数与该循环代数的张量分裂关系。至此范数商群确实与循环扩张的相对 Brauer 群同构，而不仅是其一个子群。

## 53.1 分裂矩阵代数上的半线性对称

固定有限循环 Galois 扩张 $L/k$，次数 $n$，生成元 $\sigma$。定义相对 Brauer 群为
$$
 \operatorname{Br}(L/k)=
 \ker\bigl(\operatorname{Br}(k)\longrightarrow\operatorname{Br}(L)\bigr).
$$
它的元素恰是被 $L$ 分裂的中心单代数的 Brauer 类。设 $A$ 为任意这样的中心单代数，次数为 $m$。选一个具体的 $L$ 代数同构
$$
 \iota:A\otimes_k L\xrightarrow{\ \sim\ }M_m(L).
$$
在左边有半线性自同构 $\operatorname{id}_A\otimes\sigma$，它保持乘法和单位，对 $L$ 标量则作用为 $\sigma$。通过 $\iota$ 将它运输成矩阵代数上的半线性自同构
$$
 \Phi=\iota(\operatorname{id}_A\otimes\sigma)\iota^{-1}.
$$
显然 $\Phi^n=\operatorname{id}$。而 $\Phi$ 的固定子代数恰为 $\iota(A\otimes1)$：在 $A$ 中选一组 $k$ 基，则 $A\otimes_k L$ 的任意元素由这组基附以 $L$ 系数表示；被 $\operatorname{id}_A\otimes\sigma$ 固定等价于每个系数都被 $\sigma$ 固定，所以各系数都在 $k$ 中。

在矩阵上记 $\sigma_0$ 为逐条目作用 $\sigma$。复合 $\Phi\circ\sigma_0^{-1}$ 是一个 $L$ 线性保单位代数自同构，因为两个半线性标量作用相消。由[Skolem–Noether 定理](48_skolem_noether_and_double_centralizers.md)，存在 $P\in\operatorname{GL}_m(L)$ 使此自同构由 $P$ 共轭给出。因此
$$
 \Phi(X)=P\,\sigma_0(X)\,P^{-1}.
$$
令 $V=L^m$ 为列向量空间，在 $V$ 上定义 $\sigma$ 半线性算子
$$
 U(v)=P\,\sigma_0(v).
$$
于是 $U$ 可逆，满足 $U(lv)=\sigma(l)U(v)$，且 $\Phi(X)=UXU^{-1}$。在 $V$ 上迭代 $n$ 次得 $L$ 线性算子
$$
 U^n=P\sigma_0(P)\cdots\sigma_0^{n-1}(P).
$$
由于 $\Phi^n=\operatorname{id}$，这个迭代算子与全部 $M_m(L)$ 元素交换，所以必为一个 $L$ 标量矩阵（可用所有矩阵单位逐项验证）。因此 $U^n=a I_m$，$a\in L^\times$。再因 $U$ 与其幂 $U^n$ 交换，而 $U$ 是 $\sigma$ 半线性的，故
$$
 aU=U^nU=UU^n=U(a I_m)=\sigma(a)U.
$$
由 $U$ 可逆得 $\sigma(a)=a$，从而 $a\in k^\times$。这个底域标量就是我们要找的循环代数参数。

## 53.2 两个交换作用与相对 Brauer 群满射

**定理。** 每个被 $L$ 分裂的中心单代数，在 Brauer 群中等价于某个循环代数 $(L/k,\sigma,b)$。准确地说，以前一节的 $a$ 为参数，原代数满足
$$
 A\otimes_k(L/k,\sigma,a)\simeq
 \operatorname{End}_k(V)\simeq M_{mn}(k).
$$

**证明。** 把 $A$ 通过 $\iota(A\otimes1)$ 作为 $L$ 线性算子作用在 $V=L^m$ 上。对任意 $X$ 属于这一代数，$\Phi(X)=X$，即 $UX=XU$。另一方面，$X$ 为 $L$ 线性算子，当然也与每个 $L$ 标量作用交换。

循环代数 $C(a)=(L/k,\sigma,a)$ 则可在同一空间 $V$ 上作用：域 $L$ 以标量乘法作用，循环生成元以 $U$ 作用。因为 $U l=\sigma(l)U$ 且 $U^n=aI$，所以[循环代数的定义乘法](51_cyclic_algebras_and_norm_splitting_criterion.md)恰与这些算子复合相容，给出保单位的 $k$ 代数同态 $C(a)\to\operatorname{End}_k(V)$。循环代数单且同态非零，故这一表示单射。两个代数像彼此交换，从而乘积作用
$$
 A\otimes_k C(a)\longrightarrow\operatorname{End}_k(V),
 \qquad X\otimes Y\longmapsto XY
$$
为保单位代数同态。由[中心单代数张量积仍中心单](47_central_simple_envelopes_and_scalar_extension.md)，其源为单代数，所以同态单射。其维数恰为 $\dim_k A\cdot\dim_k C(a)=m^2n^2$，而 $\dim_k V=mn$，靶维数也为 $m^2n^2$，因此同构。

这给 $[A][C(a)]=[k]$。由[循环代数的参数乘法公式](52_cyclic_algebra_tensor_corners_and_brauer_multiplication.md)，$[C(a)]^{-1}=[C(a^{-1})]$，故 $[A]=[C(a^{-1})]$，证明每个被循环扩张分裂的 Brauer 类都来自某个循环代数。

结合上一章的单射与本章的满射，得到循环相对 Brauer 群分类
$$
 \boxed{\displaystyle
 \operatorname{Br}(L/k)\cong k^\times/N_{L/k}(L^\times),\qquad
 \bar b\longmapsto[(L/k,\sigma,b)] .}
$$
这里固定了 Galois 生成元 $\sigma$。若通过前一节的半线性数据从一个给定 $A$ 恢复参数，得到的 $a$ 对应的是 $[A]^{-1}$，所以原类的参数是 $a^{-1}$。这个逆号来自上面的两个交换作用，不应混淆。

## 53.3 标量不变量为何只取决于范数陪集

我们还可直接检查前一节的 $a$ 如何依赖于辅助选择。

首先，若另一矩阵 $P'$ 也满足 $\Phi(X)=P'\sigma_0(X)(P')^{-1}$，则 $P^{-1}P'$ 与全部矩阵交换，所以 $P'=lP$，其中 $l\in L^\times$。令 $U'=lU$，迭代一个周期得到
$$
 (U')^n=N_{L/k}(l)U^n=N_{L/k}(l)a I .
$$
所以 $a$ 的模范数陪集不变。

其次，若更换分裂同构 $\iota$ 为另一同构，则它们的复合差异为一个 $L$ 线性矩阵代数自同构，仍由 Skolem–Noether 写为 $X\mapsto QXQ^{-1}$。在此坐标变化下，$\Phi$ 由 $U_Q=QUQ^{-1}$ 实施，且
$$
 U_Q^n=Q U^n Q^{-1}=a I.
$$
其 $\sigma$ 半线性矩阵部分为 $Q P\,\sigma_0(Q)^{-1}$。若再另选这个半线性实施矩阵，额外自由仅为前述非零标量，故只会乘一个范数。

最后若把 $A$ 换成 $M_r(A)$，可在分裂空间 $L^r\otimes_L V$ 上使用半线性算子逐行应用 $U$，即以矩阵 $I_r\otimes P$ 复合逐项 $\sigma$ 来实施分裂矩阵代数自同构。该算子的 $n$ 次幂仍为 $a I_{rm}$，因此模范数陪集不变。这样也直接看到这个数据只依赖 Brauer 类，而不是其矩阵外壳大小。

**应用。** 取 $k=\mathbb R,L=\mathbb C$，$\sigma$ 为复共轭。复范数像为 $\mathbb R_{>0}$，而全部中心单实代数在复数域已经分裂，所以相对群就是整个 $\operatorname{Br}(\mathbb R)$。分类给 $\mathbb R^\times/\mathbb R_{>0}$ 的两个类，对应普通实矩阵代数与实四元数代数。这与先前直接用实除代数分类得到的结论完全一致。

## 习题

<div data-mb-exercise="ch53-ex01">

给定 $L$ 线性矩阵代数自同构 $\Phi\circ\sigma_0^{-1}$ 的共轭矩阵 $P$，严格说明 $U^n$ 与全部矩阵交换，并用矩阵单位证明它必为一个标量矩阵。

</div>

<div data-mb-exercise="ch53-ex02">

设 $A$ 被一个四次循环扩张 $L$ 分裂，且次数为三。根据本章定理求与相应循环代数 $C(a)$ 的张量积的矩阵大小及 $k$ 维数。

</div>

<div data-mb-exercise="ch53-ex03">

设 $L/k$ 循环扩张次数 $n$，从秩为 $m$ 的分裂矩阵空间得到半线性算子 $U=P\sigma_0$，并有 $U^n=aI_m$。对两侧取行列式，证明 $a^m$ 为域范数；说明相应 Brauer 类的阶同时整除 $m$ 与 $n$。

</div>

<div data-mb-exercise="ch53-ex04">

令 $L=\mathbb C,k=\mathbb R,\sigma$ 为复共轭，取 $P=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。计算 $U=P\sigma_0$ 的平方，指出所得相对 Brauer 类对应哪一个实除代数。

</div>

<div data-mb-exercise="ch53-ex05">

解释若一个中心单代数的次数 $m$ 与其某个循环分裂域次数 $n$ 互素，为什么它本来就已分裂。这里不能把「被扩张分裂」直接理解为「原来分裂」，必须使用模范数阶或等价的指数约束。

</div>
