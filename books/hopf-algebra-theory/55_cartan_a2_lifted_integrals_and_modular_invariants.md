# 第五十五章　A₂ 幂提升的积分、群状元与模不变量

第 52 章通过中央关系构造了一族非齐次 Hopf 代数。虽然根元的高次幂可能不再为零，但其中若干重要不变量与第 53 章的分次代数完全相同。本章先在包含余单位的中央直因子内构造积分，再从过滤余乘确定对偶积分。最后证明提升没有制造新的群状元与斜本原元。

## 55.1 中央平均元所选择的直因子

设 $k$ 特征零，$q$ 的阶为 $N\ge2$，$M\ge2$，沿用第 52 章的提升代数
$$
 A=H_{\alpha,\beta,\gamma},\qquad
 G=\langle g,h\rangle\cong C_{MN}^2,
 \qquad G_0=g^N,\ H_0=h^N.
$$
群 $K=\langle G_0,H_0\rangle\cong C_M^2$ 在 $A$ 中中央。记
$$
 e_0=\frac{1}{M^2}\sum_{i,j=0}^{M-1}G_0^iH_0^j.
 \tag{55.1}
$$
群平均给 $e_0^2=e_0$（每个群元在双重和内出现 $M^2$ 次），且 $G_0e_0=H_0e_0=e_0$。所以 $e_0$ 是中央幂等元，$Ae_0$ 是单位为 $e_0$ 的代数直因子，并有
$$
 A\cong Ae_0\times A(1-e_0)
$$
作为代数：$u\mapsto(ue_0,u(1-e_0))$ 与两项之和互逆，两因子的交叉乘积为零。

**定理。** $Ae_0$ 作为普通代数同构于 $M=1$ 时的未提升玻色化。

**证明。** 由中央幂替换式 (52.2)、(52.4)，有
$$
 X^Ne_0=Y^Ne_0=Z^Ne_0=0.
$$
这是因为 $1-G_0,1-H_0,1-G_0H_0$ 都被 $e_0$ 消去。并且 $(ge_0)^N=(he_0)^N=e_0$。其余换序关系来自 $A$，与未提升代数相同，故向 $Ae_0$ 发送各生成元为乘上 $e_0$ 的对应元，得到从 $M=1$ 未提升玻色化出发的满射。证明维数相等即可：第 52 章给出 $A$ 作为 $k[K]$ 模的秩 $N^5$ 的自由基，乘 $e_0$ 后底环变为 $k[K]e_0=ke_0$，所以 $\dim_kAe_0=N^5$。未提升代数第 51 章亦为该维数。证毕。

这个同构是代数同构，不声称 $Ae_0$ 以原余乘构成 Hopf 子代数；例如其单位 $e_0$ 通常不为整个 $A$ 的单位。在下文中我们只利用这个中央直因子的乘法结构。

## 55.2 原代数的左右积分保持显式公式

记最高 PBW 根基元及群特征标
$$
 T=X^{N-1}Z^{N-1}Y^{N-1},\quad D=4(N-1),
 \qquad \theta(g)=q^{-2},\quad\theta(h)=1.
$$
群元的换序关系没有被提升改变，因此 $aT=\theta(a)Ta$。在中央群 $K$ 上 $\theta=1$，从而对任意 $c\in K$，右乘 $c$ 不改变 $\sum_{a\in G}\theta(a)a$ 与 $\sum_{a\in G}a$。平均后得到
$$
 e_0\sum_{a\in G}\theta(a)a=\sum_{a\in G}\theta(a)a,
 \qquad e_0\sum_{a\in G}a=\sum_{a\in G}a.
$$
所以两个元素
$$
 \Lambda_\ell=T\sum_{a\in G}\theta(a)a,
 \qquad \Lambda_r=T\sum_{a\in G}a
 \tag{55.2}
$$
都在中央直因子 $Ae_0$ 中。它们的非零性仍由提升后的 PBW 基独立性保证。

**定理。** (55.2) 分别为 $A$ 的左、右积分。按第 53 章约定，其模特征为 $\xi(g)=q^2,\xi(h)=1,\xi(X)=\xi(Y)=\xi(Z)=0$，所以 $A$ 幺模当且仅当 $N=2$。

**证明。** 在 $Ae_0$ 中可应用 55.1 的分次代数同构，最高根乘积 $Te_0$ 被每个正次数根元左右消去。因而 $X\Lambda_\ell=Y\Lambda_\ell=0$，以及 $\Lambda_rX=\Lambda_rY=0$。群平移的计算仍如第 53 章：$b\Lambda_\ell=\Lambda_\ell$、$\Lambda_rb=\Lambda_r$。因此在生成元上已验证积分等式，延拓至全部代数。有限维积分线一维，二者各生成其积分线。

同样 $\Lambda_\ell b=\theta(b)^{-1}\Lambda_\ell$，而 $\Lambda_\ell X=\Lambda_\ell Y=0$，故左积分右乘给出上述模特征 $\xi$。它是含幺代数同态，与提升关系也相容，因为 $\xi(G_0)=\xi(H_0)=1$。左积分同时为右积分当且仅当 $\xi=\varepsilon$，即 $q^2=1$。证毕。

这里并没有断言 $XT=TX=0$ 在整个提升代数中成立。真正使证明成立的是积分的群系数和使其属于 $Ae_0$；在这个直因子中根幂恢复为零。例如取 $N=2$、$\alpha\ne0$，有 $XT=\alpha(1-G_0)ZY$，由 PBW 基知一般非零，但乘 $e_0$ 后即为零。

## 55.3 对偶积分及另一槽的群状元

仍按 PBW 总次数过滤 $F_dA$，即由根指数满足 $i+2j+\ell\le d$ 的基元张成。由第 52 章，$\operatorname{gr}_F A$ 同构于第 51 章的分次玻色化，且
$$
 \Delta(F_dA)\subseteq\sum_{i+j\le d}F_iA\otimes F_jA.
$$
令 $\Gamma=g^{2(N-1)}h^{2(N-1)}$。定义线性泛函 $\lambda_\ell$ 和 $\lambda_r$ 为
$$
 \lambda_\ell(Ta)=\delta_{a,\Gamma^{-1}},
 \qquad \lambda_r(Ta)=\delta_{a,1}
 \quad(a\in G),
 \tag{55.3}
$$
并在所有较低次数基元上取零。

对 $u\in F_{D-1}A$，不论在余乘哪个槽施加这两个泛函，结果均零。对最高基元 $Ta$，比较其关联分次余乘 (53.7)：总次数为 $D$ 的两端项为 $Ta\otimes a$ 和 $\Gamma a\otimes Ta$。其他总次数等于 $D$ 的项在两个槽的次数均小于 $D$，而总次数更低的扰动项当然也如此。因此在原代数的过滤 PBW 基中，有
$$
 \Delta(Ta)=Ta\otimes a+\Gamma a\otimes Ta+U,
 \qquad U\in F_{D-1}A\otimes F_{D-1}A.
 \tag{55.4}
$$
这不仅是一个最高符号恒等式：余项所属的具体子空间已经保证它对四个槽位泛函全部不可见。故逐项读取 (55.4) 便得到
$$
 \begin{aligned}
 (\operatorname{id}\otimes\lambda_\ell)\Delta(u)&=\lambda_\ell(u)1,\\
 (\lambda_r\otimes\operatorname{id})\Delta(u)&=\lambda_r(u)1,\\
 (\operatorname{id}\otimes\lambda_r)\Delta(u)&=\lambda_r(u)\Gamma,\\
 (\lambda_\ell\otimes\operatorname{id})\Delta(u)&=\lambda_\ell(u)\Gamma^{-1}.
 \end{aligned}
 \tag{55.5}
$$
前两式确定了对偶的左右积分，后两式与分次代数的模群状元相同。$A^*$ 幺模当且仅当 $\Gamma=1$，但在本章假设 $M\ge2$ 时，$0<2(N-1)<MN$，故 $\Gamma\ne1$。因此这一整族提升的对偶代数均不幺模。

从 (55.2)、(55.3) 直接有 $\lambda_r(\Lambda_\ell)=\lambda_\ell(\Lambda_r)=1$。且 $\varepsilon(T)=0$，故原代数也均不半单。两类积分以及上述基本不变量完全不依赖三个提升参数。

## 55.4 群状元没有被过滤提升改变

**命题。** $A$ 的群状元恰为 $G$，斜本原空间 $P_{a,b}(A)$ 仍由 (51.8) 给出。

**证明。** 设 $v$ 是非零群状元，取 PBW 过滤次数恰为 $d$，即 $v\in F_dA\setminus F_{d-1}A$。若 $d>0$，则 $v\otimes v$ 的最高总过滤次数为 $2d$：投影至 $(F_d/F_{d-1})\otimes(F_d/F_{d-1})$ 的像是非零纯张量。但 $\Delta(v)$ 的总过滤次数不超过 $d$，与 $\Delta(v)=v\otimes v$ 矛盾。因此 $d=0$，而 $F_0A=kG$ 是原群代数，群状元就是 $G$（比较群基张量系数及余单位即可）。

固定 $a,b\in G$，若 $u\in P_{a,b}(A)$ 非零，且过滤次数 $d>0$，则其最高符号 $\bar u\in (\operatorname{gr}_F A)_d$ 非零，并满足
$$
 \Delta_{\operatorname{gr}_F A}(\bar u)
 =\bar u\otimes a+b\otimes\bar u.
$$
利用第 51 章已经确定的分次斜本原空间，$d$ 只能为一，且 $\bar u$ 在 $b=ga$ 时属于 $k\overline{Xa}$，在 $b=ha$ 时属于 $k\overline{Ya}$；其他情形无非零一次部分。原代数中的 $Xa,Ya$ 的余乘公式没有变化，因此在允许的情形减去对应一次元，剩下过滤零次的斜本原元，恰为 $k(a-b)$。反之这些候选均满足余乘方程，所以
$$
 P_{a,b}(A)=k(a-b)\oplus
 \begin{cases}kXa,&b=ga,\\0,&\text{否则}\end{cases}
 \oplus
 \begin{cases}kYa,&b=ha,\\0,&\text{否则}.\end{cases}
 $$
一次项与零次项 PBW 独立，确为直和。证毕。

该论证依赖最高符号非零，而不是把过滤代数中的每个齐次分量直接当成独立的余乘解。过滤可能产生低次数修正，减去实际已知斜本原元是排除这些修正的关键步骤。

## 习题

<div data-mb-exercise="ch55-ex01">

设 $N=2,M=2,\alpha=1$。计算 $XT$ 并证明 $XT\ne0$，但 $XTe_0=0$；说明为什么积分公式仍成立。

</div>

<div data-mb-exercise="ch55-ex02">

在任意提升参数下，证明 $Ae_0$ 的维数与 $M$ 无关，并写出 $N=3,M=2$ 时该中央直因子和完整提升代数的维数。

</div>

<div data-mb-exercise="ch55-ex03">

令 $N=3,M=2$。计算 $\Gamma$ 与模特征 $\xi$ 在两个群生成元上的值，并分别判断 $A,A^*$ 是否幺模。

</div>

<div data-mb-exercise="ch55-ex04">

设 $u$ 的过滤次数恰为 $d>0$。严格证明 $u\otimes u$ 不可能落入总过滤次数不超过 $d$ 的张量积子空间，并由此说明提升后没有新群状元。

</div>

<div data-mb-exercise="ch55-ex05">

任取 $a=g^ih^j$，求 $P_{a,ga}(A)$ 与 $P_{a,gha}(A)$ 的维数和一组基。说明即使 $Z^N$ 被提升为非零群代数元素，$Z$ 仍不是 $(1,gh)$ 型斜本原元。

</div>
