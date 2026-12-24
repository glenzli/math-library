# 第四十五章　Drinfeld 余乘扭转：交换子群上的余循环如何改变 Hopf 结构

固定一个代数的乘法之后，Hopf 结构还没有完全固定：余乘规定两个模怎样张量，反极规定对偶模上的作用。能否保留原代数，利用一个可逆元系统地改变余乘，同时使结合性仍然严格成立？答案是 Drinfeld 扭转。其所需条件与群上的二阶余循环方程具有相同的三因子结构，而且在含有有限交换子群的群代数中，恰好可以把普通群余循环改写成这种扭转元。本章将从一般余乘扭转的计算出发，再明确构造群代数中的扭转与反极，不需要引用抽象扭转定理来保证具体例子仍为 Hopf 代数。

## 45.1 一般双代数的余乘扭转

设 $(H,\Delta,\varepsilon)$ 是域 $k$ 上的双代数，$J\in H\otimes H$ 为可逆元。采用以下扭转约定：
$$
 \Delta^J(h)=J\Delta(h)J^{-1}.
$$
若 $J$ 满足
$$
 \begin{aligned}
 (J\otimes1)(\Delta\otimes\operatorname{id})(J)
  &=(1\otimes J)(\operatorname{id}\otimes\Delta)(J),\\
 (\varepsilon\otimes\operatorname{id})(J)&=1
   =(\operatorname{id}\otimes\varepsilon)(J),
 \end{aligned}
$$
则称 $J$ 为归一化扭转元。这里各个乘积位于 $H$ 的二重或三重张量代数中，次序不能随意交换。

**命题。** 对这样的 $J$，保持 $H$ 的乘法、单位与余单位，并将余乘换为 $\Delta^J$，得到一个双代数。

**证明。** 因 $\Delta$ 为代数同态且 $J$ 可逆，$\Delta^J$ 仍是保单位代数同态。由归一条件及本来余单位的等式，$(\varepsilon\otimes\operatorname{id})\Delta^J(h)=h$，另一侧同理。为证余结合性，记
$$
 T_L=(J\otimes1)(\Delta\otimes\operatorname{id})(J),\qquad
 T_R=(1\otimes J)(\operatorname{id}\otimes\Delta)(J).
$$
对二重张量的元素，$(\Delta^J\otimes\operatorname{id})$ 等于先作用 $\Delta\otimes\operatorname{id}$，再以 $J\otimes1$ 共轭。所以
$$
 (\Delta^J\otimes\operatorname{id})\Delta^J(h)
 =T_L(\Delta\otimes\operatorname{id})\Delta(h)T_L^{-1}.
$$
类似地，右侧迭代余乘等于 $T_R(\operatorname{id}\otimes\Delta)\Delta(h)T_R^{-1}$。因 $T_L=T_R$ 且 $\Delta$ 余结合，二者相等。这就证明了双代数的全部相容性。

以下不直接引用一般 Hopf 扭转的反极公式，而在具体群代数中验证反极存在；反极需要满足卷积逆恒等式，不能仅由换余乘的定义省略其证明。

## 45.2 交换子群的 Fourier 幂等元与扭转元

设 $G$ 为有限群，$A\le G$ 是有限交换子群，取 $k=\mathbb C$。记 $X=\widehat A$ 为复线性特征标群，以乘法写其群运算，单位为平凡特征标 $1$。对 $\chi\in X$，在群代数 $kA\subseteq kG$ 中置
$$
 e_\chi=\frac1{|A|}\sum_{a\in A}\chi(a)^{-1}a .
$$
利用有限交换群的字符正交性，有
$$
 \sum_\chi e_\chi=1,\quad e_\chi e_\psi=\delta_{\chi,\psi}e_\chi,
 \quad a=\sum_\chi\chi(a)e_\chi .
$$
群代数原余乘、余单位与反极分别是 $\Delta(g)=g\otimes g,\varepsilon(g)=1,S(g)=g^{-1}$。把 $a$ 的幂等展开代入余乘定义，再用字符正交性给
$$
 \Delta(e_\chi)=\sum_{\alpha\beta=\chi}e_\alpha\otimes e_\beta,
 \qquad \varepsilon(e_\chi)=\delta_{\chi,1},
 \qquad S(e_\chi)=e_{\chi^{-1}}.
$$

设 $\sigma:X\times X\to k^\times$ 为归一化二阶群余循环，即
$$
 \sigma(\alpha,\beta)\sigma(\alpha\beta,\gamma)
 =\sigma(\beta,\gamma)\sigma(\alpha,\beta\gamma),\qquad
 \sigma(1,\alpha)=\sigma(\alpha,1)=1.
$$
定义
$$
 J_\sigma=\sum_{\alpha,\beta\in X}
       \sigma(\alpha,\beta)e_\alpha\otimes e_\beta.
$$
因为这些张量幂等元彼此正交且和为单位，$J_\sigma$ 可逆，逆元只需将各非零系数取倒数。归一条件立即给两侧余单位恒等式。在三重张量的幂等元 $e_\alpha\otimes e_\beta\otimes e_\gamma$ 前，$(J_\sigma\otimes1)(\Delta\otimes\operatorname{id})J_\sigma$ 的系数为 $\sigma(\alpha,\beta)\sigma(\alpha\beta,\gamma)$，另一侧的系数为 $\sigma(\beta,\gamma)\sigma(\alpha,\beta\gamma)$。它们相等，所以 $J_\sigma$ 是归一化扭转元。注意即使 $A$ 不是正规子群，上述证明也有效，因为所有扭转方程都在 $kA$ 的张量代数内验证。

## 45.3 直接检验扭转后的反极

置 $u_\alpha=\sigma(\alpha,\alpha^{-1})$，并定义
$$
 U=\sum_\alpha u_\alpha e_\alpha.
$$
将余循环恒等式用于三元组 $(\alpha,\alpha^{-1},\alpha)$ 并使用归一条件，得到 $u_{\alpha^{-1}}=u_\alpha$。特别地 $U$ 可逆。我们证明
$$
 S^J(h)=U S(h)U^{-1}
$$
是扭转双代数的反极（$J=J_\sigma$）。

由于群元素 $g$ 构成代数的线性基，只须在各个 $g$ 上检验左右反极恒等式。将余乘展开为
$$
 \Delta^J(g)=
 \sum_{\alpha,\beta,\gamma,\delta}
 \frac{\sigma(\alpha,\beta)}{\sigma(\gamma,\delta)}
 e_\alpha g e_\gamma\otimes e_\beta g e_\delta .
$$
因 $S$ 为反同态，
$$
 S^J(e_\alpha g e_\gamma)=
 \frac{u_{\gamma^{-1}}}{u_{\alpha^{-1}}}
 e_{\gamma^{-1}}g^{-1}e_{\alpha^{-1}} .
$$
令 $m$ 表示代数乘法。计算 $m(S^J\otimes\operatorname{id})\Delta^J(g)$ 时，$e_{\alpha^{-1}}e_\beta$ 迫使 $\beta=\alpha^{-1}$。此时 $\sigma(\alpha,\beta)=u_\alpha=u_{\alpha^{-1}}$，消去分母 $u_{\alpha^{-1}}$。故
$$
 \begin{aligned}
 m(S^J\otimes\operatorname{id})\Delta^J(g)
 &=\sum_{\alpha,\gamma,\delta}
 \frac{u_{\gamma^{-1}}}{\sigma(\gamma,\delta)}
 e_{\gamma^{-1}}g^{-1}e_{\alpha^{-1}}g e_\delta\\
 &=\sum_{\gamma,\delta}
 \frac{u_\gamma}{\sigma(\gamma,\delta)}
 e_{\gamma^{-1}}e_\delta
 =1.
 \end{aligned}
$$
第二步对 $\alpha$ 求和得单位，最后一步只留 $\delta=\gamma^{-1}$ 的项，其系数恰为一。

计算另一侧 $m(\operatorname{id}\otimes S^J)\Delta^J(g)$ 时，$e_\gamma e_{\delta^{-1}}$ 迫使 $\delta=\gamma^{-1}$，此时反极分子 $u_{\delta^{-1}}=u_\gamma$ 消去原系数分母 $\sigma(\gamma,\delta)$。先对 $\gamma$ 求和得单位，再由 $e_\alpha e_{\beta^{-1}}$ 迫使 $\beta=\alpha^{-1}$，余下 $\sigma(\alpha,\alpha^{-1})/u_\alpha=1$，所以同样得到一。两边都等于 $\varepsilon(g)1$，由线性性反极恒等式对整个代数成立。因此 $(kG,\Delta^J,\varepsilon,S^J)$ 确为 Hopf 代数。不改变乘法，意味着其代数中心、简单模及代数维数均不变，却不意味着余乘和群状元不变。

## 45.4 余循环的余边界与扭转同构

取任意 $\nu:X\to k^\times$ 满足 $\nu(1)=1$，记 $t=\sum_\alpha\nu(\alpha)e_\alpha$。定义另一归一化余循环
$$
 \sigma'(\alpha,\beta)
 =\frac{\nu(\alpha)\nu(\beta)}{\nu(\alpha\beta)}\sigma(\alpha,\beta).
$$
其中附加因子称为二阶余边界；将它分别代入余循环方程的左右两边，两者均出现同一个因子 $\nu(\alpha)\nu(\beta)\nu(\gamma)/\nu(\alpha\beta\gamma)$，所以仍是余循环。利用 $\Delta(e_\chi)$ 的公式，
$$
 J_{\sigma'}=(t\otimes t)J_\sigma\Delta(t^{-1}).
$$
从而
$$
 \Delta^{J_{\sigma'}}(tht^{-1})
 =(t\otimes t)\Delta^{J_\sigma}(h)(t^{-1}\otimes t^{-1}).
$$
这表明 $\Phi:h\mapsto tht^{-1}$ 是两个扭转双代数之间的同构，保持余单位，因为 $\varepsilon(t)=1$。两侧均已证明为 Hopf 代数，而反极是卷积逆、具有唯一性，故同构也保持反极。也就是说，余循环相差余边界时，此构造给出同构的 Hopf 代数；这并不宣称不同余循环上同调类一定给出互不同构的 Hopf 代数。

## 习题

<div data-mb-exercise="ch45-ex01">

给出一般扭转的左迭代余乘计算，明确写出 $T_L^{-1}$ 的因子次序；说明若 $J$ 与 $\Delta(h)$ 对每个 $h$ 都交换，扭转为何不改变余乘。

</div>

<div data-mb-exercise="ch45-ex02">

设 $A=C_2=\{1,a\}$，求两个 Fourier 幂等元，逐项计算它们的余乘。验证 $\Delta(e_+)=e_+\otimes e_++e_-\otimes e_-$。

</div>

<div data-mb-exercise="ch45-ex03">

取 $X=(\mathbb Z/2)^2$，用加法记群运算。证明 $\sigma(p,q)=(-1)^{p_1q_2}$ 是归一化二阶余循环，计算 $u_p$ 及 $U^{-1}$。

</div>

<div data-mb-exercise="ch45-ex04">

若 $G$ 自身为交换群并取 $A=G$，说明任意上述 $J_\sigma$ 扭转后 Hopf 结构不变，并用反极公式核对这一点。

</div>

<div data-mb-exercise="ch45-ex05">

设归一化函数 $\nu:X\to\mathbb C^\times$，且 $\sigma(\alpha,\beta)=\nu(\alpha)\nu(\beta)/\nu(\alpha\beta)$ 本身为余边界。利用 $t$ 构造从原群 Hopf 代数到扭转 Hopf 代数的明确同构，并核对余单位。

</div>
