# 第三十三章　为什么只选一个特征，就知道整个拟对称函数

颜色把图的顶点分成几组，链的切点把偏序区间分成几段，两种做法的给分规则不同，最后却都得到一个按正整数列编排的函数。真正共享的，是可以按次序把对象拆成若干块，再在每一块上问同一个小问题：这块给几分？一个与乘法相容的标量读数，就足以把“拆几块、各块多大”全部记录下来。拟对称函数的有序下标正好保存这份记录。更强的是，若要求同时保持余乘和这一读数，就无法再随意改动输出的任何一个系数。

## 33.1　同一个读数，按各块的次数来反复取

设 $k$ 是域，$H=\bigoplus_{n\ge0}H_n$ 是连通分次 Hopf 代数。一个特征 $\zeta:H\to k$ 是保幺代数同态，本章不要求它保分次。记 $\zeta_d$ 为 $\zeta$ 在 $H_d$ 上的限制，延零到其余次数。由于 $H_0=k1$，$\zeta_0$ 正是余单位 $\epsilon_H$。

令 $\Delta^{[r]}:H\to H^{\otimes r}$ 表示有 $r$ 个输出的迭代余乘，规定 $\Delta^{[1]}=\operatorname{id}$、$\Delta^{[0]}=\epsilon_H$。对正部件的合成 $\alpha=(a_1,\ldots,a_r)$，设
$$
\zeta_\alpha=(\zeta_{a_1}\otimes\cdots\otimes\zeta_{a_r})\Delta^{[r]},
\qquad
\zeta_{\varnothing}=\epsilon_H.
\tag{33.1}
$$
在某一输出位置加一个零部件不会改变这个读数，因为该位置使用余单位，可以和迭代余乘消去。于是对 $h\in H_n$ 可定义
$$
\Psi_\zeta(h)=\sum_{|\alpha|=n}\zeta_\alpha(h)M_\alpha,
\qquad
\zeta_Q(F)=F(1,0,0,\ldots)\quad(F\in\operatorname{QSym}_k).
\tag{33.2}
$$
$\zeta_Q$ 在空合成和一部件合成上取 $1$、在两部件及以上取 $0$。有时从合成恢复布块总数容易，却容易把两块的顺序扔掉；(33.1) 不需要余交换性，$(a,b)$ 和 $(b,a)$ 的得分可以不同。

## 33.2　存在性：先验算有编号的全部细块

**定理 33.1（拟对称函数的特征泛性质）。** $\Psi_\zeta$ 是从 $H$ 到 $\operatorname{QSym}_k$ 的分次 Hopf 映射，满足 $\zeta_Q\circ\Psi_\zeta=\zeta$。而且任何满足这条性质的分次 Hopf 映射都等于 $\Psi_\zeta$。

**证明。** 首先验证乘法。在前 $m$ 个变量上求值，式 (33.2) 可改写成
$$
\Psi_\zeta(h)(x_1,\ldots,x_m)
=
\sum_{d_1,\ldots,d_m\ge0}
\bigl((\zeta_{d_1}\otimes\cdots\otimes\zeta_{d_m})\Delta^{[m]}\bigr)(h)
\,x_1^{d_1}\cdots x_m^{d_m}.
\tag{33.3}
$$
每项最多出现一个有限次数组，删掉零分量就回到某个 $M_\alpha$ 的计算。对每个固定位置 $i$，映射 $H\to k[x_i]$ 把齐次 $h_d$ 送到 $\zeta(h_d)x_i^d$，它是保幺代数同态：特征保乘法，而次数可加。右侧因此是这些同态与 $\Delta^{[m]}$ 的复合求值，保乘法和单位。对每个 $m$ 都成立，便得到拟对称函数层面的乘法等式。

对余乘，取两个合成 $\alpha,\beta$。由第十章的切口余乘，$\Delta\Psi_\zeta(h)$ 的 $M_\alpha\otimes M_\beta$ 系数是 $\zeta_{\alpha\beta}(h)$，其中 $\alpha\beta$ 为串接；允许哪一边为空。由余结合性，这又等于 $(\zeta_\alpha\otimes\zeta_\beta)\Delta(h)$，即 $(\Psi_\zeta\otimes\Psi_\zeta)\Delta(h)$ 的对应系数。空合成系数说明余单位相容。这样得到了双代数映射；源反极后接映射和目标反极前接映射都给它的卷积逆，便也保反极。只取一个变量值为一，次数 $n>0$ 时只剩合成 $(n)$ 与系数 $\zeta_n(h)$，零次同样相容，得到特征等式。

最后证唯一性。在任一 $F\in\operatorname{QSym}_n$ 中，$M_\alpha$ 的系数可由 $\Delta^{[r]}F$ 按 $\alpha$ 投影到各次，再在每一块上施 $\zeta_Q$ 读出。因为 $\alpha$ 各部件正，$\zeta_Q$ 只保留恰一部件的块，所以只有 $M_\alpha$ 可以贡献，且只贡献一次。若 $\Phi$ 是另一个保特征的分次 Hopf 映射，对 $\Phi(h)$ 作同一读取，即得到 (33.1) 的 $\zeta_\alpha(h)$；每个系数都相同，故 $\Phi=\Psi_\zeta$。$\square$

这样的说法是：若把带特征的连通分次 Hopf 代数当作对象，要求映射保持特征，则 $(\operatorname{QSym}_k,\zeta_Q)$ 是**末对象**，箭头由任意对象指向它，而不是由它唯一发向任意对象。

## 33.3　从链标志回到原来的计数

对第十一章的有界有秩偏序 Hopf 代数，取 $\zeta$ 在每个偏序基元上为 $1$。若偏序 $P$ 秩为 $n$，那么 $\Psi_\zeta(\langle P\rangle)$ 的 $M_\alpha$ 系数是所有从 $\hat0$ 到 $\hat1$、且相邻两点秩差依次是 $\alpha$ 各部件的严格链数。迭代余乘先遍历所有弱链，而要求每块次数为正正好删掉重复切点。特别地，对 $n$ 元集的布尔格 $B_n$，这就是依次选择各段新增元素，所以该系数为 $n!/(a_1!\cdots a_r!)$，与 $M_{(1)}^n$ 相同。这一说法先在整数计数层面成立，再按所选底域读系数，并未在域里除以阶乘。

对第十二章图代数，将特征换为“无边给 $1$，有边给 $0$”，则每一块必须是独立集，$(a_1,\ldots,a_r)$ 的得分就是按尺寸分到 $r$ 个编号颜色里的合法方案数。故所得正是着色对称函数，尽管泛性质的目标允许更一般的拟对称函数。若把特征换为“所有图给 $1$”，所有块都放行，即使原图有边也得到 $M_{(1)}^{|V|}$。决定答案的是选哪一个读数，而不是同一张余乘表可以放在哪种应用名称下。

## 习题

<div data-mb-exercise="ch33-ex01">

令 $H=k[x]$，$\deg x=1$，且 $\Delta x=x\otimes1+1\otimes x$；取特征 $\zeta(x)=c$。直接由 (33.1) 计算 $\Psi_\zeta(x^3)$，并同 $\Psi_\zeta(x)^3$ 对照。

</div>

<div data-mb-exercise="ch33-ex02">

在 $\operatorname{NSym}_k$ 上取特征 $\zeta(\mathbf H_j)=1$（$j\ge1$）。证明 $\Psi_\zeta(\mathbf H_n)=h_n$，其中 $h_n$ 为完全齐次对称函数；说明像是什么、核由什么关系生成。

</div>

<div data-mb-exercise="ch33-ex03">

若 $f:H\to K$ 是分次 Hopf 映射，$\xi$ 是 $K$ 的特征，证明 $\Psi_{\xi\circ f}=\Psi_\xi\circ f$。再取 $\zeta=\epsilon_H$，写出对应的映射。

</div>

<div data-mb-exercise="ch33-ex04">

取秩为 $n\ge1$ 的全序区间 $C_n$，沿用上文所有偏序类都给 $1$ 的特征。求 $\Psi_\zeta(\langle C_n\rangle)$，并在前 $m\ge1$ 个变量都置 $1$、其余置 $0$ 时求其值。

</div>

<div data-mb-exercise="ch33-ex05">

取 $H=\operatorname{QSym}_k$，把特征换为 $\zeta'(F)=F(1,1,0,\ldots)$。求 $\Psi_{\zeta'}(M_{(a)})$ 和 $\Psi_{\zeta'}(M_{(a,b)})$（$a,b\ge1$）。在特征二时这些公式变成什么？

</div>
