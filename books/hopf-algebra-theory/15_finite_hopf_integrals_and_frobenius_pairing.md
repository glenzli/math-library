# 第十五章　有限 Hopf 代数的积分与 Frobenius 配对

在有限群代数里，所有群元素的和被每个群元素左乘后固定。把“按群元素求和”换成一般 Hopf 代数以后，已经没有一张群元素清单可用，但不变条件仍可写出。本章说明为何这样的非零元素在有限维时总存在，并且只差一个倍数。证明的另一个结果是：对偶上的不变泛函给出原代数上一个非退化的乘积配对。

## 15.1　两种不变条件

设 $H$ 是域 $k$ 上的 Hopf 代数，反极记 $S$。使用 Sweedler 记号 $\Delta(h)=\sum h_{(1)}\otimes h_{(2)}$，三槽按余结合律统一记为 $h_{(1)},h_{(2)},h_{(3)}$。称 $\Lambda\in H$ 为**左积分**，若对任意 $h\in H$ 有 $h\Lambda=\varepsilon(h)\Lambda$；若 $\Lambda h=\varepsilon(h)\Lambda$，称其为**右积分**。允许零积分，它们各自形成线性子空间，分别记为 $I_\ell(H),I_r(H)$。“左”说的是任意元素 $h$ 在哪一侧乘，并不意味着积分已归一化为 $\varepsilon(\Lambda)=1$。

若 $H$ 有限维，则 $H^*$ 也是 Hopf 代数：乘法为卷积 $(\psi*\lambda)(x)=\sum\psi(x_{(1)})\lambda(x_{(2)})$，余单位为在 $1_H$ 处求值。因此 $\lambda\in I_\ell(H^*)$ 当且仅当
$$
\sum x_{(1)}\lambda(x_{(2)})=\lambda(x)1_H\qquad (x\in H).
\tag{15.1}
$$
确实，将任一 $\psi\in H^*$ 作用到 (15.1)，得到 $\psi*\lambda=\psi(1_H)\lambda$；反过来线性泛函分离向量。右积分的对应公式则把 $\lambda$ 放在第一槽。槽位不能调换，除非另有余交换性等理由。

**例 15.1（群代数与函数代数）。** 对有限群 $G$，$kG$ 中 $\Lambda=\sum_{g\in G}g$ 同时是左右积分，因为任意群元素左右乘都重新排列求和项。若 $\sum_g a_g g$ 是左积分，所有系数因左平移而相同，故左积分由该和张成；右侧同理。它的余单位是 $|G|\cdot1_k$，在某些特征下会为零。对 $k^G$（按点相乘），$\delta_e$ 则是积分，因为 $f\delta_e=f(e)\delta_e$，并且余单位 $\delta_e(e)=1$。任意积分的支撑都在 $e$：若某个 $g\ne e$ 处非零，用 $f=\delta_g$ 即违反积分条件。这里计算的是两种不同 Hopf 代数的积分，不是把群代数的元素与其上泛函混为一谈。

## 15.2　把对偶空间放进 Hopf 模基本定理

**命题 15.2（$H^*$ 的右 Hopf 模）。** 设 $H$ 有限维。在 $H^*$ 上定义右作用
$$
(\lambda\cdot h)(x)=\lambda(x S(h)),
$$
并以
$$
\sum\lambda_{\langle0\rangle}(x)\lambda_{\langle1\rangle}
       =\sum x_{(1)}\lambda(x_{(2)})\qquad (x\in H)
\tag{15.2}
$$
确定右余作用 $\rho(\lambda)=\sum\lambda_{\langle0\rangle}\otimes\lambda_{\langle1\rangle}\in H^*\otimes H$。这样得到[第六章](06_hopf_modules_and_coinvariants.md)意义下的右 Hopf 模，其余不变元就是 $I_\ell(H^*)$。

**证明。** 因 $H$ 有限维，$H^*\otimes H\to\operatorname{Hom}_k(H,H)$ 的求值映射是同构（对基及对偶基逐项写出其逆），所以 (15.2) 定义了唯一的线性余作用。$S$ 反转乘法，故
$$
((\lambda\cdot h)\cdot g)(x)=\lambda(x S(g)S(h))=\lambda(xS(hg)),
$$
并有 $\lambda\cdot1=\lambda$。对 (15.2) 施加 $\varepsilon$ 得 $\lambda(x)$，由余单位公理可知余作用有余单位。余结合律也可逐点验证：$(\rho\otimes\operatorname{id})\rho(\lambda)$ 在其第一槽对 $x$ 求值后是 $\sum x_{(1)}\otimes x_{(2)}\lambda(x_{(3)})$；$(\operatorname{id}\otimes\Delta)\rho(\lambda)$ 求值得到同一值，因为 $\Delta$ 余结合。

再检验相容性。右 Hopf 模所要求的式子是
$$
\rho(\lambda\cdot h)=\sum
(\lambda_{\langle0\rangle}\cdot h_{(1)})\otimes
\lambda_{\langle1\rangle}h_{(2)} .
$$
在右侧对 $x$ 求值，先用 (15.2) 对 $xS(h_{(1)})$ 计算，再用 $S$ 反转余乘的两个槽，得到
$$
\sum x_{(1)} S(h_{(2)})h_{(3)}\,\lambda(x_{(2)}S(h_{(1)}))
=\sum x_{(1)}\lambda(x_{(2)}S(h)).
$$
最后一步用 $\sum h_{(1)}\otimes S(h_{(2)})h_{(3)}=h\otimes1$，它是对余乘的后两槽用左反极等式再用余单位的结果。末式恰为左侧的求值。最后，$\rho(\lambda)=\lambda\otimes1$ 正是 (15.1)，所以余不变子空间如所述。

## 15.3　一维积分、可逆反极与非退化配对

**定理 15.3（有限维积分与配对）。** 设 $H$ 有限维。左右积分空间各一维；反极 $S$ 可逆。任取非零 $\lambda\in I_\ell(H^*)$，则
$$
B_\lambda(x,y)=\lambda(xy)
\tag{15.3}
$$
是非退化双线性配对，且满足 $B_\lambda(xy,z)=B_\lambda(x,yz)$。因而 $H$ 作为代数是 Frobenius 代数。

**证明。** 将 Hopf 模基本定理应用于命题 15.2：它给出线性同构
$$
I_\ell(H^*)\otimes H\longrightarrow H^*,\qquad
\lambda\otimes h\longmapsto\lambda\cdot h .
$$
比较维数，$I_\ell(H^*)$ 恰为一维。对有限维 Hopf 代数 $H^*$ 重复这个结论，再用标准同构 $H\simeq H^{**}$，得到 $I_\ell(H)$ 也是一维。固定非零 $\lambda\in I_\ell(H^*)$，上述映射给出线性同构 $h\mapsto[x\mapsto\lambda(xS(h))]$。如果 $S(h)=0$，该函数为零，故 $h=0$。有限维于是给出 $S$ 双射。将 $\varepsilon$ 作用到反极等式，再用余单位消去另一槽，得 $\varepsilon\circ S=\varepsilon$。由 $S$ 反转乘法，若 $h\Lambda=\varepsilon(h)\Lambda$，则 $S(\Lambda)S(h)=\varepsilon(S(h))S(\Lambda)$；用 $S$ 的逆也可从右积分回到左积分。因此两条积分线互相对应。

让 $y=S(h)$ 遍历 $H$，得到 $y\mapsto[x\mapsto\lambda(xy)]$ 是线性同构 $H\to H^*$。它的单射性说明右槽非退化；满射性说明，每个非零 $x$ 可由某个线性泛函读出非零值，于是也能选 $y$ 使 $\lambda(xy)\ne0$，故左槽非退化。配对相容性直接来自乘法结合。这里“Frobenius”仅指存在这样的非退化乘积配对，不声称该配对对称，也不要求 $\lambda(1_H)$ 非零。可与 [Daniel Rogalski 的第三章，命题 3.50](https://mathweb.ucsd.edu/~drogalsk/207a-s20-lecturenotes.pdf#page=55) 对照。

例如在 $kG$ 上取 $\lambda=\delta_e$，$B_\lambda(g,h)=1$ 恰当 $h=g^{-1}$，否则为 $0$；配对矩阵是一个置换矩阵，任何特征下都非退化。若特征整除 $|G|$，群代数的积分和不能按余单位归一化，配对却丝毫不退化；[下一章](16_hopf_maschke_averaging_and_sweedler_example.md)会说明归一化才是平均分裂所需的额外条件。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 对 $H=kG$，$G$ 为有限群，给出命题 15.2 中 $\delta_g$ 的右余作用及 $\delta_g\cdot h$（$h\in G$）的结果，并直接写出积分线和同构 $\delta_e\otimes h\mapsto\delta_e\cdot h$ 在基上的样子。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 对 $H=k^G$，在 $H^*$ 中以 $\lambda=\sum_{g\in G}\operatorname{ev}_g$ 作泛函。证明它是左积分，写出 $\lambda(fh)$ 的配对矩阵。若 $\operatorname{char}k$ 整除 $|G|$，说明 $\lambda(1_H)=0$ 是否影响该矩阵的非退化性。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 当 $\operatorname{char}k=p>0$，令 $H=k[x]/(x^p)$，$x$ 是本原元。验证这条关系允许 Hopf 结构下传，求 $H$ 的积分，并验证“取 $x^{p-1}$ 的系数”是 $H^*$ 的左积分。写出相应配对在幂基上的矩阵形状。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 设 $H,K$ 是有限维 Hopf 代数。证明 $H\otimes K$ 的左积分线由任意两个非零左积分的张量生成。对非零左积分泛函 $\lambda\in I_\ell(H^*)$ 与 $\nu\in I_\ell(K^*)$，写出张量积泛函的乘积配对及其非退化性的两种证明。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 若 $G$ 是无限群，证明通常群代数 $kG$ 没有非零左积分。它与例 15.1 的有限群计算相比，具体是哪一条性质失效？

</div>
