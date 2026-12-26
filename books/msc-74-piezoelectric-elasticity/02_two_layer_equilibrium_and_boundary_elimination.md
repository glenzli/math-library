# 第二章　双层平衡与混合边值消元

把两个标量压电层按同一个坐标轴相接，施加一个端部伸长和一个端部电势差。两层的应变与电场可以不同，但界面不能凭空产生额外的力或自由电荷。因此，先确定哪些量跨界面保持连续，就能把空间边值问题化成两个常数的线性方程组。

本章先从静态守恒求出这两个常数，再积分恢复端点位移与电压。相同的关系还允许换用机械力或自由电荷作为数据，可以逐一核对四种机械与电学边界搭配。

## 2.1 跨界面的应力与电位移

考虑截面归一的区间 $0\le x\le L$，在 $x=\ell_1$ 分成长度 $\ell_1,\ell_2>0$ 的两层，$L=\ell_1+\ell_2$。第 $i$ 层取常数 $(c_i,e_i,\kappa_i)$，其中 $c_i,\kappa_i>0$。设机械位移 $u$ 与电势 $\varphi$ 在界面连续，并在各层内部满足
$$
\varepsilon=u',\qquad E=-\varphi'.
$$
无体力与自由体电荷时，层内满足 $T'=0,D'=0$。假定界面没有集中机械载荷与自由面电荷，跨过界面取一个小区间并积分这两条守恒关系，得到 $T(\ell_1+)=T(\ell_1-)$、$D(\ell_1+)=D(\ell_1-)$。两式使用从左到右的同一符号约定。因此全区间只需要求共同的两个常数 $T,D$。$\varepsilon$ 与 $E$ 则可在界面处跳变。

记端点总位移差与电势降为
$$
\Delta u=u(L)-u(0)=\int_0^L\varepsilon\,dx,\qquad
V=\varphi(0)-\varphi(L)=\int_0^L E\,dx .
$$
端点数据的常见搭配是在 $\Delta u,T$ 中指定一个，并在 $V,D$ 中指定一个。只要固定 $u(0),\varphi(0)$ 作为参考，求出层内 $\varepsilon,E$ 后，分段积分就得到完整的位移和电势。

## 2.2 层内求逆与端点总关系

令 $P_i=c_i\kappa_i+e_i^2>0$。第一章的本构方程在第 $i$ 层为
$$
\begin{pmatrix}T\\D\end{pmatrix}
=\begin{pmatrix}c_i&-e_i\\e_i&\kappa_i\end{pmatrix}
 \begin{pmatrix}\varepsilon_i\\E_i\end{pmatrix}.
$$
逆矩阵给
$$
\begin{aligned}
\varepsilon_i&=\alpha_iT+\beta_iD,&
E_i&=-\beta_iT+\gamma_iD,\\
\alpha_i&=\kappa_i/P_i,&
\beta_i&=e_i/P_i,&
\gamma_i&=c_i/P_i .
\end{aligned}
$$
记 $\mathcal A=\sum_i\ell_i\alpha_i$、$\mathcal B=\sum_i\ell_i\beta_i$、$\mathcal C=\sum_i\ell_i\gamma_i$，则 $\mathcal A,\mathcal C>0$。

**命题 2.1（端点消元与唯一性）。** 双层模型满足
$$
\begin{pmatrix}\Delta u\\V\end{pmatrix}
=\begin{pmatrix}\mathcal A&\mathcal B\\-\mathcal B&\mathcal C\end{pmatrix}
 \begin{pmatrix}T\\D\end{pmatrix}.
$$
上述四种边界搭配都能唯一确定 $T,D$，因而唯一确定各层的应变与电场。

**证明。** 层内 $T,D$ 已是常数，因此 $\varepsilon_i,E_i$ 在各层内也恒定。将它们乘以各自层长再相加，得到端点关系。给定 $T,D$ 时不需再消元。给定 $T,V$ 时，由 $\mathcal C>0$ 得 $D=(V+\mathcal B T)/\mathcal C$。给定 $\Delta u,D$ 时，由 $\mathcal A>0$ 得 $T=(\Delta u-\mathcal B D)/\mathcal A$。给定 $\Delta u,V$ 时，用正的行列式 $\mathcal A\mathcal C+\mathcal B^2$ 求逆，
$$
T=\frac{\mathcal C\Delta u-\mathcal B V}{\mathcal A\mathcal C+\mathcal B^2},
\qquad
D=\frac{\mathcal B\Delta u+\mathcal A V}{\mathcal A\mathcal C+\mathcal B^2}.
$$
反代所得的分段线性 $u,\varphi$ 由从同一参考端连续积分构造，且满足给定数据，故四种情况都有解。$\square$

例如取 $\ell_1=\ell_2=1$，第 1 层参数为 $(2,1,1)$，第 2 层为 $(1,0,2)$，每组依次是 $(c,e,\kappa)$。有
$$
\mathcal A=\tfrac43,\qquad \mathcal B=\tfrac13,\qquad \mathcal C=\tfrac76.
$$
给定 $T=3,V=0$，得到 $D=6/7$，进而
$$
(\varepsilon_1,\varepsilon_2)=(9/7,3),\qquad
(E_1,E_2)=(-3/7,3/7).
$$
两层的电势降相加为零，且 $\Delta u=30/7$。短路可以使两个非零的层内场相互抵消。

## 2.3 整体内能与边界刚度

每层的 $U_i$ 是二次型，且偏导为 $T,E_i$，故 $U_i=(T\varepsilon_i+DE_i)/2$。截面归一时的总能量为
$$
\mathcal U=\sum_i\ell_i U_i
=\tfrac12(T\Delta u+DV)
=\tfrac12(\mathcal A T^2+\mathcal C D^2).
$$
若端点变量用 $(\Delta u,D)$，代入 $T=(\Delta u-\mathcal B D)/\mathcal A$，得到
$$
\mathcal U(\Delta u,D)
=\frac{(\Delta u-\mathcal B D)^2}{2\mathcal A}
 +\frac{\mathcal C}{2}D^2.
$$
其关于 $\Delta u$ 的偏导是 $T$，关于 $D$ 的偏导是 $V$，与前述端点消元一致。固定电位移时，端点应力对伸长的刚度为
$$
k_D=\frac1{\mathcal A}.
$$
固定端电压时，从消元解可读出
$$
k_V=\frac{\mathcal C}{\mathcal A\mathcal C+\mathcal B^2}
   =\frac1{\mathcal A+\mathcal B^2/\mathcal C}.
$$
因此 $k_D\ge k_V$，且等号恰在 $\mathcal B=0$ 时成立。分层样本的短路刚度要由端点电压约束求得，直接在每层施加 $E_i=0$ 一般得不到同一结果。

## 练习

<div data-mb-exercise="piezo-two-layer-uncoupled-baseline">

**练习 2.1.** 取 $\ell_1=1,\ell_2=2$、$c=(1,2)$、$\kappa=(3,1)$，且两层 $e_i=0$。给定 $\Delta u=4,V=7$，求 $T,D$、各层应变与电场，并核对两个端点积分。

</div>

<div data-mb-exercise="piezo-two-layer-double-dirichlet-elimination">

**练习 2.2.** 沿用第 2.2 节的两层参数，给定 $\Delta u=3,V=1/2$。用端点矩阵的逆求 $T,D$，再求各层 $\varepsilon_i,E_i$。

</div>

<div data-mb-exercise="piezo-two-layer-effective-stiffness-gap">

**练习 2.3.** 用第 2.2 节的参数求 $k_D,k_V$ 及其差。在 $V=0$ 的边界里，用第 2.2 节给定 $T=3$ 的样本复算 $k_V$。

</div>

<div data-mb-exercise="piezo-two-layer-reconstruct-continuous-fields">

**练习 2.4.** 沿用第 2.2 节的两层参数，取 $T=0,D=3$，且 $u(0)=\varphi(0)=0$。求整个区间内的分段位移和电势，并从所得端值核对 $\Delta u$ 与 $V$。

</div>

<div data-mb-exercise="piezo-two-layer-energy-from-layer-sums">

**练习 2.5.** 对第 2.2 节的两层参数取 $T=2,D=1$。分别把各层的正定内能积分求和，并用整体式 $\tfrac12(\mathcal A T^2+\mathcal C D^2)$ 求总内能。

</div>
