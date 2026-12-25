# 第七十二章　点爆破后，Kähler 度量怎样补足例外方向

爆破投影把整片例外除子压成一点，原来的 Kähler 形式拉回以后就不能量出它上面的切方向。只需在小邻域补上一份射影度量，似乎就能修好；但若把那份闭形式直接乘以截断函数，一般会失去闭性。可行的次序是先截断对数势，再取混合复微分：这样既把修正局限在一点附近，又让例外除子上的正度量正好留下来。

## 72.1　正的部分从对数势何处留下

设 $(X,\omega)$ 是复维数 $n\ge2$ 的 Kähler 流形，$\pi:\widetilde X\to X$ 为点 $p$ 的爆破，$E=\pi^{-1}(p)$。在 $p$ 的坐标邻域用 $z(p)=0$，选欧氏开球 $B_{r_1}\subset B_{r_2}$（$0<r_1<r_2$，且 $B_{r_2}$ 的闭包紧含于坐标邻域）。取光滑截断 $\chi$ 等于 $1$ 于 $B_{r_1}$，支撑紧含于 $B_{r_2}$。在 $\widetilde X\setminus E$ 上令
$$
      u=\pi^*(\chi\log\|z\|^2),\qquad
      \eta=\mathcal D u,\qquad
      \mathcal D=\frac{i}{2\pi}\partial\bar\partial,
\tag{72.1}
$$
远离坐标区按零延伸。按[第七十章](70_blowing_up_a_smooth_point.md)的局部模型，记 $q$ 为到方向 $[u_0:\cdots:u_{n-1}]\in\mathbb P^{n-1}$ 的投影（这里的方向坐标与 (72.1) 的函数 $u$ 无关）。在 $B_{r_1}$ 的逆像中，爆破图写 $z=t_i\,\sigma_i(w)$，其中 $\sigma_i$ 是第 $i$ 位为一的代表。因此
$$
              u=\log|t_i|^2+\log\|\sigma_i(w)\|^2,\qquad
              \eta=q^*\omega_{\mathrm{FS}}\quad (t_i\ne0),
\tag{72.2}
$$
因为在 $t_i\ne0$ 的地方第一项混合复微分为零。后一式已经是整张图里的光滑闭实 $(1,1)$ 形式，故将 $\eta$ 延伸过 $E$；各图延伸因在 $E$ 外相合而处处相合。这样得到全局光滑实闭形式，在 $E$ 上是已归一化的 Fubini–Study 形式。

## 72.2　为什么两个各有缺口的度量能合成一个正定度量

对 $\epsilon>0$，令
$$
                           \widetilde\omega_\epsilon
                                     =\pi^*\omega+\epsilon\eta .
\tag{72.3}
$$
两项都闭实且为 $(1,1)$ 型。在 $B_{r_1}$ 的逆像中且不在 $E$ 时，$\pi$ 是局部同构，故第一项正定，第二项由 (72.2) 半正定。在 $E$ 上使用 $(t_i,w)$：$d\pi$ 在 $t_i=0$ 时将 $(\dot t_i,\dot w)$ 送到 $\sigma_i(w)\dot t_i$，而 $dq$ 只看 $\dot w$。所以第一项为正于非零的径向部分，第二项为正于非零的方向部分。没有非零向量同时落在两者的核，两项加起来正定。

截断变化处在 $\pi^{-1}(\overline B_{r_2}\setminus B_{r_1})$，是离开 $E$ 的紧集。其上 $\pi^*\omega$ 正定且 $\eta$ 光滑，用 $\pi^*\omega$ 作参考范数可取有限常数 $C\ge0$，使 $|\eta(v,Jv)|\le C(\pi^*\omega)(v,Jv)$ 对所有实切向量 $v$ 成立。因此取 $0<\epsilon<1/(C+1)$ 使两项之和仍正；其余区域修正为零。由此 (72.3) 对充分小的正 $\epsilon$ 是全局 Kähler 形式，即使 $X$ 本身不紧致也能完成该局部修正。

## 72.3　修正方向上的正号为什么来自负例外类

记 $e=c_1(\mathcal O(E))$ 为 de Rham 类，$\mathcal O(E)$ 是[第七十一章](71_strict_transforms_and_canonical_discrepancy.md)构造的线丛。取其任意光滑 Hermitian 度量与沿 $E$ 单阶消失的规范截面 $s$。在 $E$ 附近，(72.2) 给 $u=\log|t_i|^2+\log\|\sigma_i(w)\|^2$，而 $\log\|s\|^2=\log|t_i|^2+\log h_i$，其中 $h_i$ 是局部标架范数平方。故
$$
                              u-\log\|s\|^2
$$
在 $E$ 外定义的全局函数，能光滑延伸到 $E$。在补集上，$\mathcal D\log\|s\|^2=-c_1(\mathcal O(E),h)$（因为截面给非零标架）。由光滑性，该差函数的混合微分在全空间等于 $\eta+c_1(\mathcal O(E),h)$。它是恰当形式，因此
$$
                [\eta]=-e,\qquad
                [\widetilde\omega_\epsilon]=\pi^*[\omega]-\epsilon e .
\tag{72.4}
$$
作为独立的符号核对，$e|_E=c_1(\mathcal O(-1))=-[\omega_{\mathrm{FS}}]$；所以减去 $e$ 才在 $E$ 上加出正形式。由 $\pi^*\omega|_E=0$ 与 (72.2)，
$$
                   \int_E(\widetilde\omega_\epsilon|_E)^{n-1}
                                   =\epsilon^{\,n-1}.
\tag{72.5}
$$
这使用第五十一章的 $\int_{\mathbb P^{n-1}}\omega_{\mathrm{FS}}^{n-1}=1$，(72.5) 是未除以阶乘的积分规范。

## 习题

<div data-mb-exercise="ch72-ex01">

**练习 72.1。** 在爆破 $\mathbb C^2$ 中以 $x=t,y=tw$ 作坐标，设 $\omega_0=\frac{i}{2\pi}(dx\wedge d\bar x+dy\wedge d\bar y)$。计算 $\pi^*\omega_0+\epsilon q^*\omega_{\mathrm{FS}}$ 在 $t=0$ 的系数，并证明对 $\epsilon>0$ 它在整个局部模型上正定。

</div>

<div data-mb-exercise="ch72-ex02">

**练习 72.2。** 在例外除子附近，将 $\log\|\pi(\cdot)\|^2$ 当成局部可积函数，求它的 $\mathcal D$ 流。指出式中哪一项在 $E$ 的补集上不可见。

</div>

<div data-mb-exercise="ch72-ex03">

**练习 72.3。** 固定坐标球，改用两种都在 $p$ 附近等于一的截断，所得修正形式 $\eta_1,\eta_2$ 未必逐点相等。直接用它们的势差证明两者的 de Rham 类相同。

</div>

<div data-mb-exercise="ch72-ex04">

**练习 72.4。** 在同一复 $n$ 维 Kähler 流形中爆破两个不同点，取彼此不交的小坐标球，分别做本章修正。写出所得形式的类与两个例外除子的 $(n-1)$ 次积分。

</div>

<div data-mb-exercise="ch72-ex05">

**练习 72.5。** 证明对 $\epsilon\ge0$，$\pi^*[\omega]+\epsilon e$ 不可能由 Kähler 形式表示。提示：限制到 $E$ 中一条射影直线，只需检查一个积分。

</div>

[本章习题解答](SOLUTIONS.md#第七十二章)
