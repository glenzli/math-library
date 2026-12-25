# 第四十章　上下都没有载荷，一块有厚度的板能让哪些波通过

前几章用薄板方程追踪挠度、转动和自由边上的波。一块实物平板却有真实的上下表面；只要波长缩短到与厚度相当，板内不同深度的材料就不必同步伸缩。把一块自由的均匀弹性层沿厚度剖开，可以问一个更直接的问题：不把厚度平均掉，只让两个表面上的剪应力和法向应力同时为零，哪些纵、横振动还能拼成沿板传播的模式？本章把这个边值问题做成两个没有正切极点的二阶行列式，并从中把长波支和厚度驻波区分开。下一章再回头检验薄板近似漏掉了多少。

## 40.1　把位移拆成两类势，不把厚度平均掉

令层占据 $-a<z<a$，总厚度 $d=2a$，沿 $x$ 无限延展。前面薄板章节的厚度在这里是 $d$，不是半厚 $a$。取平面应变，位移只有 $x,z$ 两分量，与第三个坐标无关；材料密度 $\rho>0$、Lamé 常数满足 $\mu>0,\ 3\lambda+2\mu>0$。体波速度为
$$
 c_L^2=\frac{\lambda+2\mu}{\rho},\qquad c_T^2=\frac{\mu}{\rho}.
$$
取因子 $e^{i(kx-\omega t)}$，其中 $k\in\mathbb R,\ \omega>0$。记两分量位移振幅为 $U(z),W(z)$。引入势 $\varphi(z),\psi(z)$，写
$$
 U=ik\varphi-\psi',\qquad W=\varphi'+ik\psi,\qquad
 \varphi''+p^2\varphi=0,\qquad \psi''+q^2\psi=0,
 \tag{40.1}
$$
其中 $p^2=\omega^2/c_L^2-k^2,\ q^2=\omega^2/c_T^2-k^2$。这些平方可以为负，不能在一开头就假定 $p,q$ 是两个实波数。

**命题 40.1（正频率时的势表示不漏不重）。** 对上述 $\omega>0$，(40.1) 给出势方程的解与位移 Navier 方程的解之间的线性双射。

**证明。** 用 $B=ikU+W'$ 表示散度振幅，用 $J=U'-ikW$ 表示一个约定取向的旋度振幅。Navier 方程的散度和旋度分别给
$B''+p^2 B=0$、$J''+q^2 J=0$。利用分量恒等式，Navier 方程本身还能写成
$$
 -\rho\omega^2(U,W)
   =(\lambda+2\mu)(ik B,B')+\mu(J',-ikJ).
$$
于是 $\varphi=-c_L^2B/\omega^2$、$\psi=c_T^2J/\omega^2$ 还原 (40.1)。反过来，用 (40.1) 的势方程求散度和旋度，给 $B=-\omega^2\varphi/c_L^2$ 与 $J=\omega^2\psi/c_T^2$；代回上式即得 Navier 方程和唯一性。此处必须假定 $\omega>0$。$\square$

两项自由牵引都必须消掉。应力的振幅除以 $\mu$ 后可写成
$$
 \frac{\sigma_{xz}}{\mu}=2ik\varphi'+(q^2-k^2)\psi,\qquad
 \frac{\sigma_{zz}}{\mu}=-(q^2-k^2)\varphi+2ik\psi'.
 \tag{40.2}
$$
例如 $\sigma_{xz}/\mu=U'+ikW$，代 (40.1) 即得第一式。第二式由 $\sigma_{zz}=\lambda B+2\mu W'$ 核对：$\varphi$ 的系数是 $-\lambda\omega^2/c_L^2-2\mu p^2=-\mu(q^2-k^2)$。

## 40.2　对称性把四个边界条件变成两套二阶问题

反射中面应当把垂直位移换号，而不是把两个分量都直接照抄。对称支 $S$ 的 $U$ 偶、$W$ 奇，对应 $\varphi$ 偶、$\psi$ 奇；反对称支 $A$ 则是 $U$ 奇、$W$ 偶。任一解可以按这一反射分解，因为材料与边界条件在反射下不变。

用
$$
 C(s,z)=\sum_{j=0}^\infty\frac{(-s)^jz^{2j}}{(2j)!},\qquad
 S(s,z)=\sum_{j=0}^\infty\frac{(-s)^jz^{2j+1}}{(2j+1)!}
 \tag{40.3}
$$
表示层内的偶、奇解。它们分别等于 $\cos(\sqrt{s}\,z)$、$\sin(\sqrt{s}\,z)/\sqrt{s}$，后者在 $s=0$ 直接取 $z$。当 $s<0$ 时写成实双曲函数即可。记 $C_p=C(p^2,a),\ S_p=S(p^2,a)$，对 $q$ 同理，并令 $\delta=q^2-k^2$。关于 $z$ 有 $C'=-sS,\ S'=C$。

**定理 40.2（无除法的 Rayleigh–Lamb 方程）。** 正频率下，对称和反对称板内波的存在条件分别是
$$
 \begin{aligned}
 D_S(k,\omega)&=4k^2 p^2 S_p C_q+\delta^2 C_p S_q=0,\\
 D_A(k,\omega)&=4k^2 q^2 C_p S_q+\delta^2 S_p C_q=0 .
 \end{aligned}
 \tag{40.4}
$$
允许 $p^2$ 或 $q^2$ 为零，也允许层面的某个正弦或余弦刚好为零。

**证明。** 对称取 $\varphi=A C(p^2,z),\ \psi=B S(q^2,z)$；反对称取 $\varphi=A S(p^2,z),\ \psi=B C(q^2,z)$。在 $z=a$ 把两类分别代入 (40.2)，对系数 $(A,B)$ 得到
$$
 M_S=\begin{pmatrix}-2ik p^2 S_p&\delta S_q\\-\delta C_p&2ik C_q\end{pmatrix},
 \qquad
 M_A=\begin{pmatrix}2ik C_p&\delta C_q\\-\delta S_p&-2ik q^2 S_q\end{pmatrix}.
$$
在每个奇偶子空间，两应力在 $z=-a$ 只是 $z=a$ 应力的一定号数倍，所以一个表面上的两个条件已够。行列式恰为 (40.4)；存在非零核当且仅当它为零。基底 (40.3) 从未因 $p^2$ 或 $q^2$ 过零失去归一化，命题 40.1 则保证非零势不会给出零位移。$\square$

在分母均非零的区域，乘上 $p$ 或 $q$ 再除以余弦可换成常见的正切式；但在某些厚度驻波处，这样会把原本的零矩阵写成没有意义的比值。有关经典的两类模式及长波展开，可参看 [Lamb 的原论文](https://doi.org/10.1098/rspa.1917.0008)。

## 40.3　沿板不变的极限正好给出厚度驻波频率

设 $k=0$ 且 $\omega>0$，则 $p=\omega/c_L,\ q=\omega/c_T>0$，矩阵中 $ik$ 项消失。对称支的两列分别满足
$$
 \begin{array}{rlrl}
 C_p=0 &\Longleftrightarrow \omega=(j+\tfrac12)\pi c_L/a, &\quad& j=0,1,\ldots,\\
 S_q=0 &\Longleftrightarrow \omega=j\pi c_T/a,&& j=1,2,\ldots .
 \end{array}
 \tag{40.5}
$$
第一组来自纵势，只有 $W=\varphi'$；第二组来自横势，只有 $U=-\psi'$。第一组垂直振幅是奇函数，第二组水平振幅是偶函数。反对称支要求
$$
 \begin{array}{rlrl}
 S_p=0 &\Longleftrightarrow \omega=j\pi c_L/a,&& j=1,2,\ldots,\\
 C_q=0 &\Longleftrightarrow \omega=(j+\tfrac12)\pi c_T/a,&& j=0,1,\ldots .
 \end{array}
 \tag{40.6}
$$
若两组材料速度的比例刚好使两条频率相等，就有两条独立驻波，并不是应该删掉一条重根。沿板不变、但在厚度上有节点的模式要支付有限的频率；把板的厚度先平均掉，自然不会得到这两列截止值。至于贴近零频的两条支，需要先剥离势表示在 $\omega=0$ 的退化，再从 (40.4) 展开。

## 习题

<div data-mb-exercise="ch40-ex01">

**40.1　对负的厚度波数平方，不需要复数振幅基底。** 从 (40.3) 写出 $s=0$、$s=-\kappa^2<0$ 的 $C,S$，并证明它们作为厚度方程的两条解，在这几个区域交接时仍保持常数 Wronskian。

</div>

<div data-mb-exercise="ch40-ex02">

**40.2　检查另一面的应力。** 对 $S$、$A$ 两类位移，分别判断散度 $B$、应力 $\sigma_{xz},\sigma_{zz}$ 对 $z$ 的奇偶性。说明为何在顶面令两项为零就满足底面自由条件。

</div>

<div data-mb-exercise="ch40-ex03">

**40.3　什么时候可以用正切公式。** 当 $p,q$ 非零，且 $\cos(pa),\cos(qa)$ 与 $q^2-k^2$ 非零时，将 (40.4) 化成分别含 $\tan(pa),\tan(qa)$ 的两个线性关系。指出额外把它们写成两正切之比还需要什么条件。

</div>

<div data-mb-exercise="ch40-ex04">

**40.4　同一截止频率可以有两种位移。** 取 $c_L=2c_T$、$k=0$。找出所有 $S$ 支的两列截止频率相等的情形；在第一个相等点写出两个独立位移形状，说明正切比在那里为什么丢失信息。

</div>

<div data-mb-exercise="ch40-ex05">

**40.5　还有一种没有混进来的剪切波。** 若允许位移沿与 $x,z$ 都垂直的 $y$ 方向、仍不依赖 $y$，令另两分量均为零。推导这个纯水平剪切族的自由面边界条件和全部频率。说明它为什么不在 (40.4) 的两类行列式里。

</div>

[查看习题解答](SOLUTIONS.md#第四十章)
