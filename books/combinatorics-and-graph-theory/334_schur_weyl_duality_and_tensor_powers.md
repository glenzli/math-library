# 第三百三十四章　Schur–Weyl 对偶与张量幂：为什么 Schur 多项式同时描述对称群和一般线性群的共同分解？

对称群的不可约表示由划分标号，Frobenius 特征映射将它们送为 Schur 函数。不过 Schur 函数并不只属于对称群。把同一个有限维向量空间反复作张量积，既可通过一般线性群同步改变各因子，也可通过对称群重新排列因子。这两种群作用相互交换，并且它们张成的算子代数恰互为中心化子。由此得到 Schur–Weyl 分解，其中对称群不可约表示的重数空间本身是一般线性群的不可约表示，其对角矩阵上的特征标恰为相同划分的 Schur 多项式。

## 334.1 张量幂上的两个相交换的作用

设 $V=\mathbb C^d$，$d\ge1,n\ge1$。记 $T=V^{\otimes n}$。一般线性群 $GL(V)$ 的作用为
$$
 g\,(v_1\otimes\cdots\otimes v_n)
   =gv_1\otimes\cdots\otimes gv_n.
$$
对称群 $S_n$ 的作用为
$$
 \pi\,(v_1\otimes\cdots\otimes v_n)
 =v_{\pi^{-1}(1)}\otimes\cdots\otimes v_{\pi^{-1}(n)}.
$$
这里用逆排列保证给出左群作用。两种作用交换：无论先对每个因子应用同一 $g$，还是先重排因子，最终每个位置都得到同一个原向量经 $g$ 作用的结果。

我们记 $\operatorname{End}_{S_n}(T)$ 为与所有排列作用交换的线性自同态所构成的代数，不要求其中算子可逆。类似定义 $\operatorname{End}_{GL(V)}(T)$。目标是证明这两个代数分别恰由另一种群作用的线性包给出；仅知道作用交换，还不足以推出这两个等式。

## 334.2 对称群的中心化子由一般线性群张成

令 $E=\operatorname{End}_{\mathbb C}(V)$。逐因子作用的自然线性映射
$$
 E^{\otimes n}\longrightarrow\operatorname{End}_{\mathbb C}(T),\quad
 A_1\otimes\cdots\otimes A_n\longmapsto
 (v_1\otimes\cdots\otimes v_n\mapsto A_1v_1\otimes\cdots\otimes A_nv_n)
$$
是线性同构：选取 $V$ 的一组基，每个 $E$ 中的矩阵单位的张量积得到 $T$ 中对应的一组矩阵单位，二者一一对应。

对称群作用在 $T$ 上，进而以共轭作用在 $\operatorname{End}(T)$ 上；在上述同构下，共轭恰是 $E^{\otimes n}$ 中的因子排列。因此
$$
 \operatorname{End}_{S_n}(T)\cong(E^{\otimes n})^{S_n}
$$
是所有排列固定的对称张量空间。

**引理。** 该不变张量空间由形如 $A^{\otimes n}$（$A\in E$）的张量线性张成。

**证明。** 任意不变张量等于对自身的全部因子排列取平均。由于简单张量张成 $E^{\otimes n}$，只需证明任取 $A_1,\ldots,A_n\in E$ 的对称化张量
$$
 \sum_{\pi\in S_n}A_{\pi(1)}\otimes\cdots\otimes A_{\pi(n)}
$$
是纯幂张量的线性组合。使用极化恒等式
$$
 \sum_{\pi\in S_n}A_{\pi(1)}\otimes\cdots\otimes A_{\pi(n)}
 =\sum_{S\subseteq\{1,\ldots,n\}}
   (-1)^{n-|S|}\left(\sum_{i\in S}A_i\right)^{\otimes n}.
 \tag{334.1}
$$
展开右边的每个张量幂，一项简单张量的所用指标集合若是 $J$，则它的总系数为 $\sum_{S\supseteq J}(-1)^{n-|S|}$，非零恰当 $J$ 为全部 $n$ 个指标，此时系数一。长度 $n$ 的因子序列若使用了全部 $n$ 个指标，恰是一个排列。所以展开即给左边。由于复数域中 $n!$ 可逆，对称化的和与平均生成同一线性空间，引理成立。证毕。

**定理。**
$$
 \operatorname{End}_{S_n}(T)
 =\operatorname{span}_{\mathbb C}\{g^{\otimes n}:g\in GL(V)\}.
 \tag{334.2}
$$

**证明。** 由前述引理，左侧由所有 $A^{\otimes n}$（$A\in E$）张成。对任意 $A$，矩阵多项式 $A+tI$ 的行列式是 $t$ 的次数 $d$ 首一多项式，故只在有限个 $t$ 处不可逆。选 $n+1$ 个互异的复数 $t_0,\ldots,t_n$，使 $A+t_jI$ 均可逆。向量值多项式 $F(t)=(A+tI)^{\otimes n}$ 关于 $t$ 的次数不超过 $n$。用 Lagrange 插值表达 $F(0)$，得到 $A^{\otimes n}$ 是这些可逆矩阵张量幂 $(A+t_jI)^{\otimes n}$ 的线性组合。所以左侧包含于右侧；而每个可逆矩阵的同步张量作用与因子排列交换，反向包含显然成立。证毕。

## 334.3 对称群分解中的重数空间

由[第 332 章对称群不可约表示分类](332_schur_characters_young_rule_and_branching.md)，在 $S_n$ 作用下，$T$ 可以分解成
$$
 T\cong\bigoplus_{\lambda\vdash n}W_\lambda\otimes V^\lambda,
 \tag{334.3}
$$
其中 $V^\lambda$ 是不可约 $S_n$ 表示，重数空间 $W_\lambda=\operatorname{Hom}_{S_n}(V^\lambda,T)$。这是半单分解的自然写法：同构来自各个求值映射 $f\otimes v\mapsto f(v)$，在每个不可约类型的全部拷贝上给同构。

因为一般线性群与 $S_n$ 交换，它在 $W_\lambda$ 上定义作用 $(gf)(v)=g(f(v))$。在式 (334.3) 下，$GL(V)$ 只作用于第一个因子，对称群只作用于第二个因子。

由 Schur 引理，不同的 $V^\lambda$ 之间没有非零等变映射，且每个不可约表示的等变自同态为标量，所以
$$
 \operatorname{End}_{S_n}(T)
 \cong\bigoplus_{\lambda:W_\lambda\ne0}\operatorname{End}(W_\lambda)
                     \otimes I_{V^\lambda}.
 \tag{334.4}
$$
结合式 (334.2)，一般线性群的所有元素的作用在这些重数空间上的线性包，同时填满右侧每个矩阵块，且可以独立控制各块。

**推论。** 每个非零 $W_\lambda$ 都是不可约的 $GL(V)$ 表示，而且这些表示两两不等价。

**证明。** 若某个非零 $W_\lambda$ 有真非零不变子空间，它将对所有 $GL(V)$ 元素不变，故也对它们的任意线性组合不变。式 (334.2) 与 (334.4) 表明这些线性组合在该块上给全部线性自同态，然而任何非零真子空间都不可能对全部自同态不变，矛盾。若两个不同指标的非零重数空间存在等变同构，则任意由一般线性群作用组成的线性组合在这两个空间上的作用也必须通过同构彼此对应。这与式 (334.4) 允许一个块为恒等、另一块为零矛盾。证毕。

## 334.4 反方向的中心化子

为把相互交换提升为确切的双中心化子等式，还需要验证 $S_n$ 的作用线性包填满不可约 $S_n$ 表示上的矩阵块。下面给出一般有限群的相关结论。

设 $G$ 为有限群，$U_\lambda$ 是两两不等价的有限维复不可约表示，并取酉基。记其作用矩阵为 $\rho_\lambda(g)$、维数为 $d_\lambda$。对从 $U_\lambda$ 到 $U_\mu$ 的任意线性映射 $A$，平均
$$
 \frac1{|G|}\sum_{g\in G}\rho_\mu(g)A\rho_\lambda(g)^*
$$
得到等变映射。若 $\mu\ne\lambda$，由 Schur 引理必为零；若 $\mu=\lambda$，必为标量恒等，取迹知标量为 $\operatorname{tr}(A)/d_\lambda$。

令 $A$ 只在第 $l$ 行第 $j$ 列有一个一，其余为零。比较平均矩阵的第 $k$ 行第 $i$ 列元素，得矩阵系数正交公式
$$
 \frac1{|G|}\sum_g
 (\rho_\mu(g))_{kl}\overline{(\rho_\lambda(g))_{ij}}
 =\begin{cases}
   \delta_{ki}\delta_{lj}/d_\lambda,&\mu=\lambda,\\
   0,&\mu\ne\lambda.
  \end{cases}
$$
所以群代数元素
$$
 \frac{d_\lambda}{|G|}\sum_g
       \overline{(\rho_\lambda(g))_{ij}}\,g
$$
在 $U_\lambda$ 上作用为矩阵单位 $E_{ij}$，在其他不等价不可约表示上作用为零。因而有限群作用的线性包在所出现的全部不同不可约类型上填满彼此独立的矩阵块。

回到式 (334.3)，已经证明一般线性群的重数空间彼此不等价且不可约，因此根据 Schur 引理，或者直接使用式 (334.4) 中全部独立矩阵块的中心化子，有
$$
 \operatorname{End}_{GL(V)}(T)
 =\bigoplus_{\lambda:W_\lambda\ne0}I_{W_\lambda}
                     \otimes\operatorname{End}(V^\lambda).
$$
上述有限群矩阵系数结论给出右侧恰是 $S_n$ 所有元素作用的线性包，从而
$$
 \operatorname{End}_{GL(V)}(T)
 =\operatorname{span}_{\mathbb C}\{\pi\text{ 在 }T\text{ 上的作用}:\pi\in S_n\}.
 \tag{334.5}
$$
这与式 (334.2) 一起给出 Schur–Weyl 双中心化子性质的完整证明。

## 334.5 Schur 多项式给重数空间的特征标

尚需确定哪些 $W_\lambda$ 非零及它们的维数。取可逆对角矩阵 $g=\operatorname{diag}(x_1,\ldots,x_d)$，和循环型为 $\nu$ 的 $\pi\in S_n$。

在张量基 $v_{i_1}\otimes\cdots\otimes v_{i_n}$ 上，因子排列 $\pi$ 固定该基向量当且仅当同一循环的各指标全部相等；未被固定的基向量不给迹贡献。同步对角作用则在每个固定基向量上的特征值为 $\prod_{j=1}^n x_{i_j}$。对长度为 $k$ 的一个循环，选定公共指标 $i$ 的贡献为 $x_i^k$，遍历指标得到 $p_k(x_1,\ldots,x_d)$。各循环独立选择，故
$$
 \operatorname{tr}_T(g\pi)=p_\nu(x_1,\ldots,x_d).
 \tag{334.6}
$$
另一方面由式 (334.3)，设 $s^W_\lambda(X)=\operatorname{tr}_{W_\lambda}(g)$，若空间为零则此函数为零。组合迹按各块相加，给
$$
 p_\nu(X)=\sum_{\lambda\vdash n}s^W_\lambda(X)\chi^\lambda(\nu).
$$
对所有循环型用特征标正交性配对，利用第 331–332 章的识别，
$$
 s^W_\lambda(X)=
 \sum_{\nu\vdash n}\frac{\chi^\lambda(\nu)}{z_\nu}p_\nu(X)
 =s_\lambda(X).
 \tag{334.7}
$$
此等式首先对可逆对角矩阵成立，而右侧为 Schur 多项式；左侧作为张量幂中子表示的对角作用的迹亦为多项式，故可延拓到任意变量值。特别地取 $x_1=\cdots=x_d=1$，
$$
 \dim W_\lambda=s_\lambda(1^d).
$$
若 $\ell(\lambda)>d$，其第一列长度超过字母数，不存在半标准表，Schur 值为零。若 $\ell(\lambda)\le d$，填每行均为对应行号就构成一张半标准表，故 Schur 值为正。结合前面的不可约性，得到 Schur–Weyl 分解
$$
 (\mathbb C^d)^{\otimes n}
 \cong\bigoplus_{\substack{\lambda\vdash n\\\ell(\lambda)\le d}}
              W_\lambda\otimes V^\lambda,
 \tag{334.8}
$$
其中 $W_\lambda$ 为两两不等价的不可约 $GL_d(\mathbb C)$ 表示，具有对角特征标 $s_\lambda(x_1,\ldots,x_d)$，通常称为 Schur 模。以上证明仅分类了这些张量幂中出现的多项式表示，并未声称所有一般线性群的有限维表示都必须出现在单个固定次数的张量幂中。

## 334.6 两个维数公式

由式 (334.8) 取总维数，
$$
 d^n=\sum_{\lambda\vdash n,\ \ell(\lambda)\le d}
        s_\lambda(1^d)f^\lambda.
 \tag{334.9}
$$
这将[钩含量公式](153_schur_bialternants_and_hook_content.md)与标准 Young 表数的钩长公式放到同一个表示论恒等式中。它也与 Robinson–Schensted–Knuth 对应对长为 $n$ 的 $d$ 字母词的计数相呼应。

另外，$\operatorname{End}_{S_n}(T)$ 同构于 $E^{\otimes n}$ 中的对称不变空间。$E$ 的维数为 $d^2$，对其一组基，不变张量有由各总次数为 $n$ 的基向量多重集对应的对称化张量组成的基：不同多重集由互不相交的简单张量轨道支持。故其维数为 $\binom{d^2+n-1}{n}$。再用式 (334.4) 取维数，
$$
 \binom{d^2+n-1}{n}
 =\sum_{\lambda\vdash n,\ \ell(\lambda)\le d}
       s_\lambda(1^d)^2.
 \tag{334.10}
$$
这从中心化子的一般结构得出另一个具体的 Schur 函数平方和恒等式。

## 习题

<div data-mb-exercise="ch334-ex01">

取 $n=2$、$d\ge2$。根据换位在张量平方上的特征空间，分别识别 Schur–Weyl 分解中对应 $(2)$ 与 $(1,1)$ 的两个重数空间，并求它们的维数。

</div>

<div data-mb-exercise="ch334-ex02">

取 $d=2,n=3$。写出全部非零 Schur–Weyl 分量，计算每个一般线性群重数空间与对称群不可约因子的维数，并核对张量幂总维数。

</div>

<div data-mb-exercise="ch334-ex03">

在 $d=2,n=3$ 时，令 $g=\operatorname{diag}(1,2)$，$\pi$ 为一个换位。用循环积公式 (334.6) 算出 $\operatorname{tr}_T(g\pi)$，再由 Schur–Weyl 分量的特征标求和核对。

</div>

<div data-mb-exercise="ch334-ex04">

在 $d=2,n=3$ 时，用不变张量多重集计数及矩阵块维数平方和两种方法计算 $\operatorname{End}_{S_3}((\mathbb C^2)^{\otimes3})$ 的维数。

</div>

<div data-mb-exercise="ch334-ex05">

取 $d=3,n=3$，借助钩含量公式求三个形状 $(3),(2,1),(1,1,1)$ 的 Schur 模维数，再结合标准 Young 表数核对式 (334.9)。

</div>
