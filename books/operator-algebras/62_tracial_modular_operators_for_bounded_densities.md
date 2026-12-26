# 第六十二章　改用一份不交换的密度，模演化从哪里来

当迹就是参考态时，迹平方空间中的取伴随是反酉对合。但是若参考态换成一份非标量正密度，交换两个算子以后读数可能不再相同。对于有共同正下界的有界密度，本章可以直接在原迹平方空间里构造取伴随的新规则、它的正因子及其生成的动力学，而不需要先建立一般无界模算子理论。

## 62.1　在迹平方空间固定一份可逆密度

设 $M$ 为非零 von Neumann 代数，$\tau$ 为忠实正规迹态，$K=L^2(M,\tau)$。沿用[第六十章](60_tracial_standard_representation_and_bounded_vectors.md)的左乘 $L_a$、右乘 $R_a$ 与反酉对合 $Jx=x^*$。固定 $h\in M$ 满足
$$
mI\le h\le CI,\qquad 0<m\le C<\infty,\qquad \tau(h)=1.
\tag{62.1}
$$
定义新态 $\omega(a)=\tau(ha)$，以及向量 $\Omega_h=h^{1/2}\in K$。它是忠实正规态，因为 $\tau(ha)=\tau(h^{1/2}a h^{1/2})$ 在正元上非负，并且 $\omega(a)\ge m\tau(a)$ 对正元成立；正规性来自固定乘法与 $\tau$。由迹性质，$\omega(a)=\langle\Omega_h,L_a\Omega_h\rangle_2$，且 $\|\Omega_h\|_2=1$。

由于 $h^{1/2}$ 在 $M$ 中可逆，$\{a h^{1/2}:a\in M\}=M$，所以 $\Omega_h$ 是左表示的循环向量；若 $L_a\Omega_h=0$，则 $\tau$ 的忠实性给 $ah^{1/2}=0$，从而 $a=0$，故它也是分离向量。在这批稠密向量上定义反线性规则
$$
S_0(a\Omega_h)=a^*\Omega_h .
$$
若密度不等于单位，它不必保持迹平方长度。

## 62.2　取伴随规则的正因子

**命题 62.1（有界密度的模算子）。** 在假设 (62.1) 下，$S_0$ 延拓为有界反线性对合 $S$，并且
$$
S=J\Delta^{1/2},\qquad
\Delta=L_hR_{h^{-1}}.
\tag{62.2}
$$
$\Delta$ 为正可逆算子，满足 $J\Delta J=\Delta^{-1}$。特别地对 $\xi\in K$ 有 $\|S\xi\|_2^2=\langle\xi,\Delta\xi\rangle_2$；这唯一确定了正因子 $\Delta$。

**证明。** $L_h$ 与 $R_{h^{-1}}$ 都是正可逆算子：它们的正平方根分别为 $L_{h^{1/2}},R_{h^{-1/2}}$，其逆亦由左右乘给出。两个作用交换，故积是正可逆，其正平方根为 $L_{h^{1/2}}R_{h^{-1/2}}$。对 $a\Omega_h$，
$$
\begin{aligned}
J L_{h^{1/2}}R_{h^{-1/2}}(a h^{1/2})
&=J(h^{1/2}a)\\
&=a^* h^{1/2}=S_0(a\Omega_h).
\end{aligned}
$$
所以 $J\Delta^{1/2}$ 是有界延拓。由密度及 $S_0^2=I$ 得 $S^2=I$。再用第六十章的对合关系
$$
J L_h R_{h^{-1}} J=R_h L_{h^{-1}}=\Delta^{-1}.
$$
因为 $J$ 为反酉，取范数平方给 $\|S\xi\|_2^2=\|\Delta^{1/2}\xi\|_2^2=\langle\xi,\Delta\xi\rangle_2$。这些二次型读数通过极化唯一确定有界自伴算子，故正因子唯一。

因此在此情形，新的取伴随规则可理解为：先按左右密度作一个正的拉伸，再取通常的迹平方反酉对合。$\|\Delta\|\le C/m$，故 $S$ 的范数不大于 $\sqrt{C/m}$，反过来的同一界由 $S^2=I$ 控制。这里的有界性依赖密度有正下界，并不处理一般态所对应的无界算子。

## 62.3　正因子的虚幂给出自同构群

**定理 62.2（模自同构与复时间读数）。** 在上述条件下定义 $\sigma_t(a)=h^{it}a h^{-it}$（$t\in\mathbb R$）。它们组成范数连续于每个固定输入的含幺星自同构一参数群，保持 $\omega$，并满足
$$
\Delta^{it}L_a\Delta^{-it}=L_{\sigma_t(a)},\qquad
\Delta^{it}\Omega_h=\Omega_h .
\tag{62.3}
$$
将 $\sigma_t(a)$ 延拓成复参数 $\sigma_z(a)=h^{iz}a h^{-iz}$，则有下列代数形式的 KMS 关系：
$$
\omega(ab)=\omega(b\,\sigma_{-i}(a)).
\tag{62.4}
$$
本章在这个具体有界密度演化下使用该复时间约定。

**证明。** $\log h$ 是有界自伴元，所以 $h^{it}=e^{it\log h}$ 为酉元，且这些指数相乘对应实参数相加。因指数幂级数在有界复参数上范数收敛，$t\mapsto h^{it}$ 范数连续，共轭便给所述自同构群。迹循环及 $h$ 与其函数交换给
$\omega(\sigma_t(a))=\tau(h h^{it}a h^{-it})=\tau(ha)$。

令 $A=L_{\log h}$、$B=-R_{\log h}$。它们是交换的有界自伴算子，且 $e^A=L_h$、$e^B=R_{h^{-1}}$（右乘作用在同一个元的幂上不改变次序）。因此 $e^{A+B}=\Delta$，在正可逆算子的函数演算中 $\log\Delta=A+B$。从而
$$
\Delta^{it}=L_{h^{it}}R_{h^{-it}} .
$$
对左乘作共轭时，两端右乘互相抵消且与左乘交换，得到 (62.3) 第一式；第二式来自 $h^{it}h^{1/2}h^{-it}=h^{1/2}$。

复参数形式定义中的指数函数整解析。令 $z=-i$，得 $\sigma_{-i}(a)=hah^{-1}$。于是
$$
\omega(b\,\sigma_{-i}(a))=\tau(hbhah^{-1})
=\tau(bha)=\tau(hab)=\omega(ab),
$$
正好得到 (62.4)。

**推论 62.3（固定点与中心化子）。** 对 $a\in M$，以下等价：
1. $\omega(ab)=\omega(ba)$ 对每个 $b\in M$ 成立。
2. $ah=ha$。
3. $\sigma_t(a)=a$ 对每个 $t\in\mathbb R$ 成立。

**证明。** 迹循环给
$\omega(ab)-\omega(ba)=\tau((ha-ah)b)$。
若条件 1 成立，取 $b=(ha-ah)^*$，忠实性得 $ha-ah=0$。条件 2 反推条件 1 立即成立，并且通过函数演算给与 $h^{it}$ 交换，所以推出条件 3。若条件 3 成立，在 $t=0$ 求范数导数得 $i[\log h,a]=0$。因 $h=e^{\log h}$，得到条件 2。这个固定点代数称为态 $\omega$ 的中心化子。特别地，$\omega$ 是迹当且仅当 $h$ 位于 $Z(M)$。

## 习题

[查看本章题解](SOLUTIONS.md#第六十二章)

<div data-mb-exercise="ch62-ex01">

**练习 62.1（两个权重的模谱）。** 在 $M=M_2(\mathbb C)$ 中取归一化迹，$h=\operatorname{diag}(3/2,1/2)$。在四个矩阵单位上计算 $\Delta$、$S$ 及 $\sigma_t$ 的作用，并给出 $\Delta$ 的全部特征值。

</div>

<div data-mb-exercise="ch62-ex02">

**练习 62.2（恢复原来的迹）。** 在任意 $M$ 中令 $h=I$。计算 $\Omega_h,S,\Delta,\sigma_t$、中心化子。若 $h$ 只是某个中心正可逆元且 $\tau(h)=1$，说明模算子是否也必为恒等。

</div>

<div data-mb-exercise="ch62-ex03">

**练习 62.3（重复特征值留下完整矩阵块）。** 在 $M_3(\mathbb C)$ 取归一化迹，$h=\operatorname{diag}(3/4,3/4,3/2)$。求中心化子、$\sigma_t(E_{13})$、$\sigma_t(E_{31})$，并证明 $\sigma_t$ 保持迹平方范数。

</div>

<div data-mb-exercise="ch62-ex04">

**练习 62.4（复时间的符号不能反过来）。** 在练习 62.1 中取 $a=E_{12}$、$b=E_{21}$，计算 $\omega(ab)$、$\omega(b\sigma_{-i}(a))$ 和 $\omega(b\sigma_i(a))$，核对 (62.4)。

</div>

<div data-mb-exercise="ch62-ex05">

**练习 62.5（零密度方向导致规则不良定义）。** 在 $M_2(\mathbb C)$ 取归一化迹，令 $h=\operatorname{diag}(2,0)$。证明 $\Omega_h$ 不再是分离向量，并找出 $a$ 使 $a\Omega_h=0$ 而 $a^*\Omega_h\ne0$。说明为何不能直接定义同一个 $S_0$。

</div>
