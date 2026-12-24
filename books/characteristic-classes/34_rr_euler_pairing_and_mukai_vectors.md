# 第三十四章　曲面 Riemann–Roch 的 Euler 配对与 Mukai 向量

上一章建立了秩与 Chern 类组合成的判别式，并证明它在线丛扭转下保持、又等于 End 丛的第二 Chern 类。在光滑射影曲面上，对两个向量丛的同态及高阶 Ext 的交错维数同样由这些低次 Chern 数据决定。通过把 Hirzebruch–Riemann–Roch 应用到 $E^*\otimes F$，本章得到一般曲面的 Euler 双线性配对，并将其在 K3 曲面的特例重写为 Mukai 向量的整数配对。这种形式特别有助于读出稳定丛的一阶自扩张空间维数，同时需要明确：Ext 维数的计算并不自动证明具体模空间非空或无奇点。

## 34.1　曲面上的 Euler 配对

设 $X$ 为光滑复射影曲面，$E,F$ 为全纯向量丛，秩分别为 $r,s$。定义
$$
\chi(E,F)=\sum_{i=0}^2(-1)^i\dim_{\mathbb C}\operatorname{Ext}^i(E,F).
\tag{34.1}
$$
由于 $E$ 局部自由，标准层 Ext 与全局 Ext 比较给 $\operatorname{Ext}^i(E,F)\cong H^i(X,E^*\otimes F)$：局部高阶 Ext 为零，因此从全局 Hom 的层上同调得到这些群。故可以用 HRR 计算 $\chi(E,F)$。

记 $a=c_1(E),b=c_1(F)$、$z_E=\operatorname{ch}_2(E)$、$z_F=\operatorname{ch}_2(F)$，以及 $c=c_1(T_X)$。以下若一个次数四类写在积分之外，理解为评价于曲面基本类。

**定理 34.1（一般曲面的 Euler 配对公式）。** 有
$$
\chi(E,F)=rs\chi(\mathcal O_X)
+\int_X\left(\frac{(rb-sa)c}{2}+rz_F+sz_E-ab\right).
\tag{34.2}
$$

**证明。** 对偶的 Chern 特征齐次分量按奇偶变号，因为形式根取负。故截断到次数四有
$$
\operatorname{ch}(E^*)=r-a+z_E,\qquad
\operatorname{ch}(F)=s+b+z_F.
$$
两者相乘得到零次 $rs$、次数二为 $rb-sa$、次数四为 $rz_F+sz_E-ab$。曲面 Todd 类为 $1+c/2+(c^2+c_2(T_X))/12$。乘积的次数四部分恰等于 (34.2) 中积分式，加上 $rs$ 乘结构层的 HRR 被积项。由第二十五章 HRR 得结论。证毕。

这个式子揭示一般曲面上 $\chi(E,F)$ 不必对称：交换 $E,F$ 后，只有与 $c_1(T_X)$ 相乘的次数二项反号。因此
$$
\chi(E,F)-\chi(F,E)=\int_X(rb-sa)c.
\tag{34.3}
$$
当典范类在有理上同调中为零时，Euler 配对对称。

**推论 34.2（自扩张交错和与判别式）。** 对秩 $r$ 丛，
$$
\chi(E,E)=r^2\chi(\mathcal O_X)-\Delta(E)[X].
\tag{34.4}
$$

**证明。** 在 (34.2) 中取 $F=E$，于是秩相同，次数二项消失，其余为 $2r z_E-a^2=-\Delta(E)$，由上一章的判别式公式即得结论。也可直接观察 $\operatorname{End}(E)$ 秩 $r^2$、第一 Chern 类为零、第二 Chern 类为 $\Delta(E)$，对 End 丛应用 HRR 得到相同式子。证毕。

## 34.2　K3 曲面的 Mukai 向量

设 $X$ 为光滑复射影 K3 曲面，即这里使用的假设为光滑连通、$K_X\cong\mathcal O_X$ 且 $H^1(X,\mathcal O_X)=0$。由 Serre 对偶，$h^2(\mathcal O_X)=h^0(\mathcal O_X)=1$，所以 $\chi(\mathcal O_X)=2$。又 $c_1(T_X)=0$，HRR 给 $\int_Xc_2=24$。记 $[\mathrm{pt}]\in H^4(X;\mathbb Z)$ 为积分等于一的生成类，则
$$
\operatorname{td}(T_X)=1+2[\mathrm{pt}],\qquad
\sqrt{\operatorname{td}(T_X)}=1+[\mathrm{pt}].
\tag{34.5}
$$
平方根恒等式因 $[\mathrm{pt}]^2=0$ 直接验证。

**定义 34.3（K3 曲面上的 Mukai 向量）。** 对全纯向量丛 $E$，定义
$$
v(E)=\operatorname{ch}(E)\sqrt{\operatorname{td}(T_X)}
=(r,a,t),
\qquad t=r+\int_X\operatorname{ch}_2(E),
\tag{34.6}
$$
三部分分别对应次数零、二、四（四次部分通过积分识别为整数坐标）。

**命题 34.4（Mukai 向量的整性）。** 对 K3 曲面上的全纯向量丛，$t$ 为整数。

**证明。** 由 $\operatorname{ch}_2(E)=a^2/2-c_2(E)$，关键是 $a^2[X]$ 为偶数。$a=c_1(\det E)$，它来自全纯行列式线丛；将该线丛代入 (26.1)，因 $K_X=0$ 且 $\chi(\mathcal O_X)=2$，有
$$
\chi(X,\det E)-2=\frac12 a^2[X].
$$
左端为整数，故 $a^2[X]/2$ 整数，$t=r+a^2[X]/2-c_2(E)[X]$ 也为整数。证毕。

在 $H^0(X)\oplus H^2(X)\oplus H^4(X)$ 的三分量记法中，定义 Mukai 配对
$$
\langle (r,a,t),(s,b,u)\rangle=a\cdot b-ru-st.
\tag{34.7}
$$
该配对在所述整数坐标上取整数，且对角值为 $a^2-2rt$。对来自线丛第一 Chern 类的 $a$，上面证明已保证对角值为偶数。

**定理 34.5（Euler 配对的 Mukai 形式）。** K3 曲面上两个全纯丛有
$$
\chi(E,F)=-\langle v(E),v(F)\rangle.
\tag{34.8}
$$

**证明。** 在一般式 (34.2) 中取 $c_1(T_X)=0,\chi(\mathcal O_X)=2$：
$$
\chi(E,F)=2rs+r\int_Xz_F+s\int_Xz_E-a\cdot b.
$$
由 $v(E)=(r,a,r+\int z_E)$、$v(F)=(s,b,s+\int z_F)$，将后两个标量代入 (34.7) 的负号即得到完全相同的表达式。证毕。

特别地，
$$
\langle v(E),v(E)\rangle
=a^2-2r\left(r+\frac{a^2}{2}-c_2(E)[X]\right)
=\Delta(E)[X]-2r^2.
\tag{34.9}
$$
所以 (34.4) 在 K3 曲面上正是 $\chi(E,E)=-v(E)^2$。

## 34.3　线丛扭转的 Mukai 等距变换

设 $L$ 为全纯线丛，$\ell=c_1(L)$。

**命题 34.6（扭转保存 Mukai 配对）。** 若 $v(E)=(r,a,t)$，则
$$
v(E\otimes L)=
\left(r,a+r\ell,t+a\cdot\ell+\frac r2\ell^2\right).
\tag{34.10}
$$
将同一变换施加到两个 Mukai 向量，配对 (34.7) 不变。

**证明。** Chern 特征乘法给 $v(E\otimes L)=v(E)e^\ell$。展开至次数四，读出零、二、四次分量就是 (34.10)，且 $\ell^2/2$ 由 命题 34.4 同样的线丛 RR 论证为整数。对两个向量，配对的第一项改变为
$$
(a+r\ell)\cdot(b+s\ell)=a\cdot b+s\,a\ell+r\,b\ell+rs\ell^2.
$$
后两项则额外减去
$$
r(b\ell+s\ell^2/2)+s(a\ell+r\ell^2/2),
$$
恰好抵消第一项的全部变化。因此配对不变。证毕。

这与上一章判别式在线丛扭转下不变相一致；它还同时控制两个不同向量之间的配对，而不仅是单个丛的自配对。

## 34.4　斜率稳定丛的自扩张维数

给定射影曲面的 ample 除子 $H$，正秩无挠层 $E$ 的斜率定义为
$$
\mu_H(E)=\frac{c_1(E)\cdot H}{\operatorname{rank}E}.
$$
本节的斜率稳定条件指每个秩严格在零与 $\operatorname{rank}E$ 之间的非零子层均具有严格较小的斜率。

**引理 34.7（稳定向量丛的单纯性）。** 若全纯向量丛 $E$ 在光滑连通复射影曲面上斜率稳定，则每个全纯自同态为标量倍恒等，即 $\operatorname{Hom}(E,E)\cong\mathbb C$。

**证明。** 设 $\varphi:E\to E$ 为自同态。其特征多项式系数是整个连通紧复曲面上的全纯函数，故为常数。选取其任一复特征值 $\lambda$，则 $\psi=\varphi-\lambda\operatorname{id}$ 的行列式恒零。如果 $\psi$ 非零，则它在泛点上的像 $I$ 具有严格介于零与 $r$ 之间的秩，核 $K$ 亦是正秩真子层；二者均无挠。稳定性给 $\mu_H(I)<\mu_H(E)$ 与 $\mu_H(K)<\mu_H(E)$。但短正合 $0\to K\to E\to I\to0$ 中秩和第一 Chern 类可加，所以 $\mu_H(E)$ 是这两斜率按秩的加权平均，不可能严格大于二者，矛盾。因此 $\psi$ 恒零，$\varphi=\lambda\operatorname{id}$。证毕。

**定理 34.8（K3 上稳定丛的一阶自扩张）。** 若 $E$ 为 K3 曲面上的斜率稳定向量丛，则
$$
\dim_{\mathbb C}\operatorname{Ext}^1(E,E)
=2+\langle v(E),v(E)\rangle
=\Delta(E)[X]-2r^2+2.
\tag{34.11}
$$

**证明。** 由引理 34.7，$\dim\operatorname{Ext}^0(E,E)=1$。利用曲面的经典 Serre 对偶，且 $K_X\cong\mathcal O_X$，得到
$$
\operatorname{Ext}^2(E,E)\cong\operatorname{Hom}(E,E\otimes K_X)^*
\cong\mathbb C,
$$
所以二次 Ext 也维数一。于是 (34.1) 的交错和为 $2-\dim\operatorname{Ext}^1(E,E)$，定理 34.5 又给 $\chi(E,E)=-v(E)^2$，整理得第一式。第二式由 (34.9) 得到。证毕。

例如秩二稳定丛若 $c_1=0$、$c_2[X]=k$，则 $\Delta[X]=4k$，故 $\dim\operatorname{Ext}^1=4k-6$。维数非负给 $k\ge2$ 的必要条件（$k$ 为整数）。但该式不能据此断言每个 $k\ge2$ 都存在如此稳定的向量丛。要研究实际的模空间平滑性或实现问题，还需进一步的变形障碍理论与存在定理。

## 习题

<div data-mb-exercise="ch34-ex01" data-mb-answer="ch34-ex01-answer">

**习题 34.1。** 令 $E,F$ 为曲面上线丛，第一 Chern 类分别为 $a,b$。由 (34.2) 推导 $\chi(E,F)=\chi(\mathcal O_X)+\tfrac12(b-a)\cdot(b-a-K_X)$。

</div>

<div data-mb-exercise="ch34-ex02" data-mb-answer="ch34-ex02-answer">

**习题 34.2。** 在 K3 曲面上，若线丛 $L$ 的第一 Chern 类 $a$ 满足 $a^2=6$，计算 $v(L)$、自配对及 $\chi(L,L)$。

</div>

<div data-mb-exercise="ch34-ex03" data-mb-answer="ch34-ex03-answer">

**习题 34.3。** 在 K3 曲面上取秩二丛 $E$，$c_1(E)=0,c_2(E)[X]=4$。求 Mukai 向量、自配对与 Euler 自配对。若另外假设它斜率稳定，求 $\dim\operatorname{Ext}^1(E,E)$。

</div>

<div data-mb-exercise="ch34-ex04" data-mb-answer="ch34-ex04-answer">

**习题 34.4。** 若 Mukai 向量 $v=(2,a,3)$，给 $a^2=4,\ell^2=2,a\ell=1$，计算线丛扭转后的向量的新标量坐标及自配对，与原自配对比较。

</div>

<div data-mb-exercise="ch34-ex05" data-mb-answer="ch34-ex05-answer">

**习题 34.5。** 利用引理 34.7 与 Serre 对偶，说明 K3 上的线丛（秩一、斜率稳定）的一阶自扩张为零。解释为什么 (34.11) 并不单独证明任意给定向量丛模空间非空。

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
