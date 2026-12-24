# 第五十二章　循环代数的张量矩阵角：两个参数相乘如何给出 Brauer 乘积

范数判据说明，固定一个循环域扩张时，循环代数是否分裂正好由参数是否属于范数像决定。不过若把两个循环代数相张，其维数变为原来单个循环代数维数的平方，看起来并不像同一族参数化的代数。为什么它们在 Brauer 群中的乘积应由两个参数的普通乘法给出？关键是从张量积中选取一个适当幂等元，以矩阵角取掉多余的矩阵外壳。我们将用 Galois 扩张的张量分解具体构造这个幂等元和整组矩阵单位，再识别角代数，从而严格导出参数范数商群到 Brauer 群的单射。

## 52.1 Galois 对角幂等元

延续[循环代数的记号](51_cyclic_algebras_and_norm_splitting_criterion.md)，固定有限循环 Galois 扩张 $L/k$（次数 $n$，生成元 $\sigma$）。设 $A(a),A(b)$ 对应两个非零底域参数，分别以 $u,v$ 为实施 $\sigma$ 的可逆元，且 $u^n=a,v^n=b$。记
$$
 C=A(a)\otimes_k A(b).
$$
在 $C$ 中包含交换子代数 $D=L\otimes_k L$。由有限可分扩张的本原元定理，可取 $\theta$ 使 $L=k(\theta)$。其最小多项式 $P(X)$ 在 $L$ 中分解为互异线性因子 $\prod_{j=0}^{n-1}(X-\sigma^j(\theta))$。所以中国剩余定理给
$$
 D\simeq L[X]/(P(X))\simeq\prod_{j=0}^{n-1}L,
 \qquad x\otimes y\longmapsto\bigl(x\sigma^j(y)\bigr)_{j=0}^{n-1}.
$$
令 $\pi_j$ 为第 $j$ 个投影映射，令 $e_j$ 为在第 $j$ 个坐标为一、其余为零的幂等元。它们两两正交且和为一，$e_jD$ 同构于 $L$。特别 $e=e_0$ 对应乘法映射 $x\otimes y\mapsto xy$ 的坐标。

置 $w=u\otimes1,\ z=u\otimes v$。这些元可逆，并通过共轭在 $D$ 上分别作用为 $\sigma\otimes\operatorname{id}$ 与 $\sigma\otimes\sigma$。从各坐标计算：
$$
 \pi_j((\sigma\otimes\operatorname{id})(d))
   =\sigma(\pi_{j-1}(d)),\qquad
 \pi_j((\sigma\otimes\sigma)(d))
   =\sigma(\pi_j(d)),
$$
下标按模 $n$ 取值；在简单张量 $d=x\otimes y$ 上可直接核对，再由线性性延伸。因此 $we_jw^{-1}=e_{j+1}$，而 $z$ 固定每个 $e_j$。特别 $w$ 循环置换全部幂等元，$z$ 与 $e$ 交换，并在角 $eD$ 上实施 $\sigma$。

## 52.2 从矩阵单位剥去多余外壳

定义
$$
 E_{ij}=w^i e w^{-j},\qquad 0\le i,j<n.
$$
它们满足
$$
 E_{ij}E_{kl}=\delta_{jk}E_{il},\qquad
 \sum_i E_{ii}=1.
$$
的确，若 $j=k$，中间成为 $e^2=e$；若 $j\ne k$，$e w^{k-j}e=0$，因为 $w^{k-j}e=e_{k-j} w^{k-j}$ 且 $e=e_0$ 与非零下标的幂等元正交。最后 $E_{ii}=e_i$，故和为一。

对含这样一组矩阵单位的代数，取角代数 $D_0=eCe$（单位为 $e$）。我们可建立明确的同构
$$
 C\simeq M_n(D_0),\qquad
 c\longmapsto (E_{0i}cE_{j0})_{i,j}.
$$
每个条目均在角中，因为 $eE_{0i}=E_{0i}$、$E_{j0}e=E_{j0}$。对乘积，插入 $\sum_j E_{j0}E_{0j}=\sum_j E_{jj}=1$ 得矩阵乘法规则。逆映射是 $(d_{ij})\mapsto\sum_{i,j}E_{i0}d_{ij}E_{0j}$，将两式复合并利用矩阵单位规则即验证互逆。由 $\dim_k C=n^4$，得 $\dim_k D_0=n^2$。

在 $D_0$ 内，$eD\simeq L$，可将 $l\in L$ 识别为 $e(l\otimes1)$。令 $U=ez=ze\in D_0$，它在角中可逆，因为逆元为 $ez^{-1}$；由共轭公式有
$$
 U\,e(l\otimes1)=e(\sigma(l)\otimes1)U,\qquad
 U^n=e z^n=ab\, e.
$$
所以得到从循环代数 $A(ab)$ 到 $D_0$ 的保单位代数同态，具体将 $l u^i$ 送到 $e(l\otimes1)U^i$，乘法关系保证它尊重定义公式。由于 $A(ab)$ 单，且 $e$ 不为零，此同态单射。两边维数均为 $n^2$，故是同构。因此我们证明了实际的代数同构
$$
 \boxed{A(a)\otimes_k A(b)\simeq M_n(A(ab)).}
$$
这是比 Brauer 类乘法更具体的结论：矩阵大小为 $n$，所用矩阵单位也完全写出。

## 52.3 参数范数商群的 Brauer 嵌入

沿用[第四十九章的 Brauer 群记号](49_brauer_group_stable_matrix_classes_and_index.md)，上述矩阵角公式给
$$
 [A(a)]\,[A(b)]=[A(ab)].
$$
因此 $\phi:k^\times\to\operatorname{Br}(k)$，$a\mapsto[A(a)]$ 为群同态：乘法已经验证，而 $A(1)$ 由范数判据分裂，给单位元素。其核严格等于 $N_{L/k}(L^\times)$，因为 Brauer 类等于单位当且仅当中心单代数分裂，而第五十一章的范数判据已证明后者等价于参数是范数。由群同态的第一同构定理得到单射
$$
 \boxed{\displaystyle k^\times/N_{L/k}(L^\times)
          \hookrightarrow \operatorname{Br}(k),\qquad
          \bar a\mapsto[A(a)].}
$$
其像落入标量扩张到 $L$ 的核，因为所有这些循环代数都在 $L$ 上分裂。本章没有证明反过来所有被 $L$ 分裂的中心单代数都来自循环代数；这需要进一步的下降或相对 Brauer 群理论。

还可立即得到以下结论：

- $A(a),A(b)$ 的 Brauer 类相同当且仅当 $a/b$ 是域范数。由于二者次数都是 $n$，Brauer 等价时唯一除代表相同，矩阵大小也由总维数确定，所以二者实际上同构。反向也可使用上一章的参数换元。
- $[A(a)]$ 在 Brauer 群中的阶等于参数 $a$ 在范数商群中的阶，并且整除 $n$：事实上 $a\in k^\times$ 的范数为 $a^n$，所以 $[A(a)]^n=[A(a^n)]=[k]$。这并不表示阶总等于次数。
- 对二次扩张 $L=k(\sqrt d)$，上述实际同构成为 $(d,a)_k\otimes_k(d,b)_k\simeq M_2((d,ab)_k)$。因此 Brauer 群中两个四元数类可以通过将第二参数相乘来合并，只要固定的是同一个二次扩张。

**例：有限域范数。** $L=\mathbb F_{q^n}$，$k=\mathbb F_q$，Galois 生成元可取 $x\mapsto x^q$。范数为 $b^{(q^n-1)/(q-1)}$。有限域的乘法群为循环群，若 $g$ 是 $L^\times$ 的生成元，则其范数的阶恰为 $q-1$，所以范数映射满射到 $k^\times$。因而所有以这一循环扩张构造的循环代数都分裂。这个结论仅由范数直接得出，不需要在此额外断言一般有限域中心单代数的分类。

## 习题

<div data-mb-exercise="ch52-ex01">

当 $n=2$ 时，令 $L=k(\sqrt d)$，其中 $\operatorname{char}k\ne2$ 且 $d$ 不是平方。用 $1\otimes1,\sqrt d\otimes\sqrt d$ 表示两个对角幂等元 $e_0,e_1$，并验证 $w=u\otimes1$ 将它们交换。

</div>

<div data-mb-exercise="ch52-ex02">

设 $n=3$。按照本章矩阵单位定义，计算 $E_{12}E_{20}$、$E_{12}E_{10}$、$E_{02}E_{20}$，再说明为什么 $eCe$ 的维数是九。

</div>

<div data-mb-exercise="ch52-ex03">

设 $L/k$ 循环扩张次数六，且在范数商群中 $a$ 的阶恰为三。求 $[A(a)]$ 的阶，说明 $A(a^3)$ 的矩阵形式，并判断 $A(a^2)$ 是否分裂。

</div>

<div data-mb-exercise="ch52-ex04">

在 $k=\mathbb Q,L=\mathbb Q(\sqrt2)$ 中，利用第五十一章的范数结论及 $N(1+\sqrt2)=-1$，说明 $(2,3)_{\mathbb Q}$ 与 $(2,-3)_{\mathbb Q}$ 是否同构；求 $(2,3)_{\mathbb Q}\otimes(2,3)_{\mathbb Q}$ 的矩阵形式。

</div>

<div data-mb-exercise="ch52-ex05">

令 $L=\mathbb F_{3^2}$、$k=\mathbb F_3$，取 $L=\mathbb F_3[i]$ 且 $i^2=-1$，$\sigma(i)=-i$。找出 $L$ 中范数为底域非平凡参数 $2$ 的元素，并解释相应次数二循环代数为何分裂。

</div>
