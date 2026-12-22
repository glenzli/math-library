# 第五章　余模、矩阵系数与对偶代数作用

群表示给定一个群元素，问它怎样改变一个向量。群代数还有另一种作用方向：从同一个向量出发，读出它分别属于哪些群标签、在各标签上有多少分量。后一种结构是余模。余模不先要求余代数有限维；但在有限维时，把余作用对最后一个输出配对，又可以得到普通的模。区分这两个方向，才能辨清“群表示”和“群分次”在群代数及其对偶中的位置。

## 5.1　先把向量的输出分成两部分

固定域 $k$。取余代数 $(C,\Delta_C,\varepsilon_C)$，张量积均在 $k$ 上，不要求 $C$ 有乘法。

**定义 5.1（右余模）。** 右 $C$ 余模是向量空间 $V$ 连同线性映射 $\rho_V:V\to V\otimes C$，满足
$$
(\rho_V\otimes\operatorname{id}_C)\rho_V
=(\operatorname{id}_V\otimes\Delta_C)\rho_V,\qquad
(\operatorname{id}_V\otimes\varepsilon_C)\rho_V=\operatorname{id}_V.
$$
第一式说两种进一步拆分的结果都在 $V\otimes C\otimes C$ 中，并且相等；第二式把最后一项取余单位，得到原向量。右余模之间的映射 $F:V\to W$ 要求线性且 $(F\otimes\operatorname{id}_C)\rho_V=\rho_W F$。

以下记 $\rho_V(v)=\sum v_{\langle0\rangle}\otimes v_{\langle1\rangle}$。尖括号标明输出的位置：位置 $0$ 在余模里，后续位置在余代数里。它们不表示基向量的编号。求和是代数张量积中的有限和，不断言展开的各个纯张量是唯一的。

**例题 5.2（给群标签就是给余作用）。** 对任一群 $G$，在群代数 $k[G]$ 上取 $\Delta(g)=g\otimes g$、$\varepsilon(g)=1$。证明其右余模恰对应于 $G$ 分次的向量空间 $V=\bigoplus_{g\in G}V_g$，这里每个向量只涉及有限个分量，分次不要求 $G$ 交换。

**解。** 按群元素基，把 $\rho_V(v)$ 唯一写成有限和 $\sum_g v_g\otimes g$。余结合律成为
$$
\sum_g \rho_V(v_g)\otimes g=\sum_g v_g\otimes g\otimes g.
$$
比较最后一槽的群元素基，得 $\rho_V(v_g)=v_g\otimes g$。取 $V_g=\{v:\rho_V(v)=v\otimes g\}$。余单位等式给出 $v=\sum_g v_g$；若一批同次分量满足 $\sum_g v_g=0$，施加 $\rho_V$ 后比较群元素的系数，得各 $v_g=0$，故是直和。反过来，给定这样的直和，用同一公式定义余作用，两条余模公理逐个分量检查即得。余模映射恰为保持各 $V_g$ 的线性映射，因为它满足 $\rho_W(Fv)=Fv\otimes g$ 对每个 $v\in V_g$ 成立；反向用直和分解相加。

这不是给每个 $g$ 指定一个可逆线性算子。右 $k[G]$ 余模记的是向量的标签分量，而 $k[G]$ 的模才从群元素得到算子。

## 5.2　选一组基后，余作用留下哪些系数

**命题 5.3（矩阵系数的余乘）。** 若 $V$ 有一组有限基 $v_1,\ldots,v_d$，将余作用的矩阵系数定义为
$$
\rho_V(v_j)=\sum_{i=1}^d v_i\otimes c_{ij},\qquad c_{ij}\in C.
$$
这里 $i$ 是输出向量的基编号，$j$ 是输入向量的基编号。右余模的两条公理恰等价于
$$
\Delta_C(c_{ij})=\sum_{\ell=1}^d c_{i\ell}\otimes c_{\ell j},
\qquad
\varepsilon_C(c_{ij})=\delta_{ij}.
$$
若整个余模非零，这些系数的线性张成空间是 $C$ 的余子代数，也就是余乘落在自身的张量平方中、余单位从 $C$ 限制得到的子空间。

**证明。** 一方面
$$
(\rho_V\otimes\operatorname{id})\rho_V(v_j)
=\sum_{i,\ell}v_i\otimes c_{i\ell}\otimes c_{\ell j},
$$
另一方面 $(\operatorname{id}\otimes\Delta_C)\rho_V(v_j)=\sum_i v_i\otimes\Delta_C(c_{ij})$。比较 $v_i$ 的系数得到第一式；比较余单位公理两侧的 $v_i$ 系数得到第二式。反过来，用这两个公式核对每个基向量即可得到公理。余乘公式把任一 $c_{ij}$ 送入张成空间的张量平方，余结合与余单位等式便从 $C$ 限制下来；$\varepsilon_C(c_{ii})=1$ 确保它在 $d>0$ 时非零。若 $V=0$，空矩阵公式没有条目，仍给唯一的零空间余作用。

换基会改变各 $c_{ij}$，但不会改变其张成空间。确实，若 $w_j=\sum_i v_i P_{ij}$，其中标量矩阵 $P$ 可逆，则新的系数矩阵为 $P^{-1}(c_{ij})P$。这是在 $C$ 中取标量线性组合，不需要 $C$ 自身有乘法。反向换基又把旧系数表示为新系数的线性组合，所以两套张成空间相同。

## 5.3　对最后的输出配对，就得到普通作用

[第二章](02_antipode_convolution.md)的卷积定义给 $C^*=\operatorname{Hom}_k(C,k)$ 一个代数结构：
$$
(\varphi*\psi)(c)=\sum\varphi(c_{(1)})\psi(c_{(2)}),
\qquad\text{单位为 }\varepsilon_C.
$$
此处 $c_{(1)},c_{(2)}$ 表示余乘 $\Delta_C(c)$ 的两个输出，与 $V$ 的基编号无关。只构造这个乘法不要求 $C$ 有限维。

**定理 5.4（有限维余代数的对偶作用）。** 给定右 $C$ 余模 $V$，式
$$
\varphi\cdot v=(\operatorname{id}\otimes\varphi)\rho_V(v)
$$
定义了左 $C^*$ 模。若 $C$ 有限维，此构造在同一个向量空间上给出右 $C$ 余作用与左 $C^*$ 模结构的双向对应，映射在两边保持结构的条件也一致。

**证明。** 左作用的结合性可由余结合律逐项读出：
$$
\varphi\cdot(\psi\cdot v)
=\sum v_{\langle0\rangle}\,\varphi((v_{\langle1\rangle})_{(1)})\,
\psi((v_{\langle1\rangle})_{(2)})
=(\varphi*\psi)\cdot v.
$$
单位作用由余单位公理得到。若 $C$ 有限维，取一组基 $c_a$ 与其对偶基 $\varphi_a$。给定左 $C^*$ 模，定义
$$
\rho_V(v)=\sum_a (\varphi_a\cdot v)\otimes c_a .
$$
与任意 $\varphi$ 配对其最后一槽，确得 $\varphi\cdot v$。因此基的选择不影响这张图：所有线性泛函的配对能区分 $V\otimes C$ 中的元素。类似地，配对后两槽的 $\varphi,\psi$ 时，余结合式的两边分别给出 $\varphi\cdot(\psi\cdot v)$ 与 $(\varphi*\psi)\cdot v$，故相等；在末槽用 $\varepsilon_C$ 则得到余单位公理。所有双泛函配对能区分 $V\otimes C\otimes C$，所以原来的余结合式成立。两个构造经配对后互为逆。对映射的相容式作相同的单槽配对，就得到保持左作用的条件，反过来也成立。

有限维条件不可随意去掉。例如取 $G=\mathbb Z$。$C=k[G]$ 的全线性对偶是 $k^G$ 的逐点乘法代数，令它左乘作用在自身上。每个点函数 $\delta_g$ 都把常值函数 $1$ 送到非零的 $\delta_g$。若这来自右 $k[G]$ 余作用，则例题 5.2 中 $1$ 只能有有限多个非零标签分量，而 $\delta_g$ 的作用恰是读出第 $g$ 个分量。两者矛盾，故这个左模不是这样得到的右余模。

## 5.4　两个余模能够怎样一起读

**命题 5.5（双代数上的余模张量积）。** 若 $H$ 是双代数，$V,W$ 为右 $H$ 余模，则 $V\otimes W$ 的右余作用可取为
$$
\rho_{V\otimes W}(v\otimes w)=
\sum (v_{\langle0\rangle}\otimes w_{\langle0\rangle})
\otimes v_{\langle1\rangle}w_{\langle1\rangle}.
$$
其中相乘的次序是先 $V$ 的系数、后 $W$ 的系数。

**证明。** 这张线性映射先把两份余作用合在一起，再把两个来自 $H$ 的输出按所示次序相乘。由于 $\varepsilon_H$ 保乘法，对最后一槽取余单位即还原 $v\otimes w$。为验余结合律，把 $v,w$ 各自迭代余作用的三个位置按 $\langle0\rangle,\langle1\rangle,\langle2\rangle$ 排列。先在余模因子上再拆一次时，右边的两个输出依次为 $v_{\langle1\rangle}w_{\langle1\rangle}$ 与 $v_{\langle2\rangle}w_{\langle2\rangle}$。若用 $\Delta_H$ 再拆已相乘的系数，由 $\Delta_H$ 保乘法，得到同样次序的两项。两式的向量因子均为 $v_{\langle0\rangle}\otimes w_{\langle0\rangle}$，故相等。

在群代数的例子里，若 $v$ 的标签是 $g$，$w$ 的标签是 $h$，则 $v\otimes w$ 的标签是 $gh$。这一步解释了为什么要用双代数而非只用余代数：双代数的乘法使来自两个余模的标签能合在一起。下一章则将一份右作用和一份右余作用放在同一个向量空间上，研究它们怎样相容。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1。** 设 $g,h$ 为余代数 $C$ 的群状元，在二维空间取候选公式 $\rho(v_1)=v_1\otimes g,\ \rho(v_2)=v_1\otimes u+v_2\otimes h$。写出 $u$ 必须满足的条件，并在 $C=k[G]$ 且 $g\ne h$ 时求出所有这样的 $u$。在此情形找到一个换基使混合项消失。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2。** 在有基 $c_{ij}$（$1\le i,j\le d$）的空间上取 $\Delta(c_{ij})=\sum_\ell c_{i\ell}\otimes c_{\ell j}$、$\varepsilon(c_{ij})=\delta_{ij}$。判断它是否为余代数，并计算对偶基的卷积。若 $V$ 用命题 5.3 的公式接受余作用，相应的左对偶代数作用是什么？

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3。** 在 $k[S_3]$ 的右余模中，令 $V=kv$ 的标签为 $g=(12)$，$W=kw$ 的标签为 $h=(23)$。证明通常的翻转 $v\otimes w\mapsto w\otimes v$ 不是右余模映射，并指出这个反例用了群的什么性质。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4。** 对有限群 $G$，从函数余代数 $k^G$ 的右余模出发，写成 $\rho(v)=\sum_{g\in G}T_g(v)\otimes\delta_g$。直接由余模公理求 $T_gT_h$ 和 $T_e$；反过来由一个左群表示构造这份余作用。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5。** 设 $\operatorname{char}k=0$，$C=k[x]$ 的余乘由 $x$ 本原给出。证明有限维右 $C$ 余模等价于给一个幂零线性算子 $D:V\to V$，对应公式为 $\rho_V(v)=\sum_{n\ge0} D^n(v)\otimes x^n/n!$。说明右侧为何是有限和。

</div>
