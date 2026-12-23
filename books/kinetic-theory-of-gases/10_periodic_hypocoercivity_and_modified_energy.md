# 第十章　碰撞不直接消去密度，为何密度波纹终会消失

若某一时刻每个位置的速度分布都已经达到本地平衡，碰撞项此刻处处为零。但如果不同位置的密度仍不同，下一时刻不同速度会把它们带到不同位置，重新产生碰撞能消耗的差异。普通的平方范数只记录眼前的碰撞损失，看不见即将发生的变化。本章在每个空间波数上给能量加一项密度与通量的混合项，从而用一条不依赖最高空间频率的估计证明周期域上的长时收敛。

## 10.1 速度平均与碰撞看得见的部分

沿用第八、九章的速度、权重和可逆碰撞：$\pi_i>0,\ \sum_i\pi_i=1$，速度满足 $\sum_i\pi_i v_i=0$；$Q$ 对加权内积 $\langle u,w\rangle_\pi=\sum_i\pi_i\overline{u_i}w_i$ 自伴，$Q\mathbf1=0$，且对零均值 $g$ 有 $\langle g,Qg\rangle_\pi\le-\gamma\|g\|_\pi^2$（$\gamma>0$）。令 $P$ 为到常数速度向量的正交投影。这里不取扩散极限，研究
$$
\partial_t f_i+v_i\cdot\nabla_x f_i=(Qf)_i
$$
在 $\mathbb T^d=(\mathbb R/2\pi\mathbb Z)^d$ 上的解。用第九章的逐 Fourier 模构造，从所有 $L^2$ 初值都有解；不需要假设初值有空间导数才能谈论 $L^2$ 收敛。

对非零波数 $k$ 写 $r=|k|$、$n=k/r$，令 $V_n=\operatorname{diag}(n\cdot v_i)$、$a=V_n\mathbf1$。中心化假定给 $Pa=0$。把此模记作 $z=m\mathbf1+g$，其中 $m=\langle\mathbf1,z\rangle_\pi$、$Pg=0$；记 $J=\langle a,g\rangle_\pi$、$\alpha=\|a\|_\pi^2$。直接从 $z'=Qz-ir V_n z$ 得
$$
m'=-irJ,\qquad
g'=Qg-ir ma-ir(I-P)V_n g,\qquad
J'=\langle Qa,g\rangle_\pi-ir\alpha m-ir\langle a,V_n g\rangle_\pi .
\tag{10.1}
$$
普通能量的导数仅有 $\operatorname{Re}\langle z,Qz\rangle_\pi\le-\gamma\|g\|_\pi^2$。特别是 $g=0$ 的时刻，这个导数看不见任何非零的 $m$。

## 10.2 对交叉项求导，把密度也放进损失

设速度协方差正定，找 $a_*>0$ 使所有单位向量 $n$ 有
$\sum_i\pi_i(n\cdot v_i)^2\ge a_*$。
记 $V=\max_i|v_i|$、$H=V\|Q\|_{\pi\to\pi}+V^2$。定义
$$
\mu(r)=\frac r{1+r^2},\qquad
\chi(r)=\frac {r^2}{1+r^2},\qquad
\mathcal E_k=\frac{\|z\|_\pi^2}{2}-\eta\mu(r)\operatorname{Re}(i\overline mJ).
$$
这里 $\eta>0$ 取到使 $\eta V\le1$ 且
$\eta(V^2+H^2/(2a_*))\le\gamma/2$。
因 $\mu\le1/2$、$|J|\le V\|g\|_\pi$，交叉项的绝对值至多为 $\|z\|_\pi^2/4$，故
$$
\tfrac14\|z\|_\pi^2\le\mathcal E_k\le\tfrac34\|z\|_\pi^2.
\tag{10.2}
$$

**定理 10.1（有限速度的频率一致衰减）。** 对每个 $k\ne0$，令 $c_0=\min(\gamma/2,\eta a_*/2)>0$，则
$$
\|z(t)\|_\pi\le\sqrt3\,\exp\!\left[-\tfrac23 c_0\chi(r)t\right]\|z(0)\|_\pi .
\tag{10.3}
$$

**证明。** 由（10.1）直接求导，
$$
\frac{d}{dt}\operatorname{Re}(i\overline mJ)
 =r\alpha|m|^2-r|J|^2
  +\operatorname{Re}\big(i\overline m\langle Qa,g\rangle_\pi
                       +r\overline m\langle a,V_n g\rangle_\pi\big).
$$
所以在修正能量的导数中出现 $-\eta\chi(r)\alpha|m|^2$。正号的 $\eta\chi(r)|J|^2$ 至多为 $\eta V^2\|g\|_\pi^2$。余下的混合项在绝对值上不超过 $\eta H\sqrt{\chi(r)}\,|m|\|g\|_\pi$，因为 $\mu\le\sqrt\chi,\ \chi\le\sqrt\chi$。按配方或 Young 不等式，后者至多是
$$
\tfrac12\eta a_*\chi(r)|m|^2+
              \tfrac{\eta H^2}{2a_*}\|g\|_\pi^2 .
$$
由对 $\eta$ 的选择，
$$
\dot{\mathcal E}_k\le-\tfrac\gamma2\|g\|_\pi^2
                       -\tfrac{\eta a_*}{2}\chi(r)|m|^2
                     \le-c_0\chi(r)\|z\|_\pi^2 .
$$
从（10.2）右侧得到 $\dot{\mathcal E}_k\le-(4/3)c_0\chi(r)\mathcal E_k$，积分后再用（10.2）左侧，开平方即得（10.3）。

小波数时 $\chi(r)$ 约为 $r^2$，跟第九章的扩散尺度一致；大波数时它至多为一，不能从这个界断言空间正则性有所增加。这种在碰撞本身不耗散全部变量时，通过输运与碰撞的配合证得衰减的方法常称为次强制性，可与 [Dolbeault、Mouhot 和 Schmeiser 的修正能量方法](https://doi.org/10.1016/j.crma.2009.02.025) 对照；这里给出的是有限速度的直接证明。

## 10.3 从单一波数得到整个周期域的平衡

记 $\bar m$ 为初始空间和速度的联合平均。在零波数，速度平均保持为 $\bar m$，其余分量按 $Q$ 至少以 $e^{-\gamma t}$ 衰减。非零整数波数满足 $r\ge1$，因而 $\chi(r)\ge1/2$。将（10.3）平方，对波数求和并用 Parseval，得到
$$
\|f(t)-\bar m\mathbf1\|_{L^2_\pi}
      \le\sqrt3\,e^{-c_0t/3}\|f(0)-\bar m\mathbf1\|_{L^2_\pi}.
$$
这里空间按归一化 Haar 测度取 $L^2$ 范数。规范化不影响衰减，只使 $\bar m$ 的定义不带体积因子。

**例题 10.2（方向覆盖不全时的静止波纹）。** 在二维只取速度 $\pm(v,0)$，则 $f_i(t,x,y)=h(y)$ 对所有速度都相同，对任意周期函数 $h\in L^2$ 是一个解。碰撞因常速度分布为零，输运也因没有竖向速度为零。如果 $h$ 非常数，解永远不趋向均匀态。故不能从速度碰撞有谱隙单独推出整个空间的平衡。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**10.1** 固定非零波数，假设某一时刻 $z=m\mathbf1$、$m\ne0$。计算普通能量和修正能量在该时刻的导数。说明这时哪一个量已经记录到输运造成的后续耗散。

</div>

<div data-mb-exercise="ch10-ex02">

**10.2** 若存在一个非零整数向量 $k_*$ 使得 $k_*\cdot v_i=0$ 对所有 $i$ 成立，写出一个非均匀实平衡态。若 $Q$ 有谱隙，解释它为什么不能排除这个例子。

</div>

<div data-mb-exercise="ch10-ex03">

**10.3** 换到周期长度为 $L$ 的立方平坦环面，保持同一份速度及碰撞数据。写出定理 10.1 证明给出的整体衰减率，说明 $L\to\infty$ 时它的量级。

</div>

<div data-mb-exercise="ch10-ex04">

**10.4** 证明对逐模解还有 $\|z(t)\|_\pi\ge e^{-\|Q\|_{\pi\to\pi}t}\|z(0)\|_\pi$。用单一高频初值说明，固定 $t>0$ 时该演化作为从 $L^2$ 到任意正阶空间 Sobolev $H^s$ 的线性映射不可能有界。

</div>

<div data-mb-exercise="ch10-ex05">

**10.5** 二维等权四速为 $(v,0),(-v,0),(0,w),(0,-w)$，$v,w>0$，且 $Q=\gamma(P-I)$。求可用的最大 $a_*$、$\|Q\|_{\pi\to\pi}$ 和第八章的扩散张量，说明哪一方向使这个模型的均匀下界变小。

</div>
