# 第十三章　卷积对数为什么能抽出本原元

在张量 Hopf 代数里，两个本原元的乘积通常不再本原，但它们的交换子仍本原。遇到一个较长的字，能否不预先猜括号，而用一套固定运算去掉余乘中的混合项？第四章的连通分次保证卷积幂逐次消失，在此基础上可以对恒等映射取卷积对数。余交换恰使两份余乘输出在卷积中可交换，原本的乘法关系也就能转成加法关系。

## 13.1 从有限卷积级数定义对数

设 $H=\bigoplus_{d\ge0}H_d$ 是特征零域 $k$ 上的连通分次 Hopf 代数，$H_0=k1$。这里分次记录次数，张量乘法仍是普通乘法，不加分次交换符号。对任一带单位的结合代数 $B$，$\operatorname{Hom}_k(H,B)$ 的卷积为
$$
f*g=m_B(f\otimes g)\Delta,\qquad u_B(h)=\varepsilon(h)1_B.
$$
如果 $f,g$ 分别在低于 $r,s$ 的次数上消失，则 $f*g$ 在低于 $r+s$ 的次数上消失：余乘每项的两次数相加等于输入次数，故至少一边低于各自门槛。因而对于 $f(1)=1_B$，可取
$$
\log^*(f)=\sum_{m\ge1}\frac{(-1)^{m-1}}{m}(f-u_B)^{*m},\qquad
\exp^*(e)=u_B+\sum_{m\ge1}\frac{e^{*m}}{m!}\quad(e(1)=0).
\tag{13.1}
$$
在每个齐次输入上，这些和只取有限项。形式指数与形式对数的单变量互逆恒等式因此可在这里代入。若两个靠近单位的映射在卷积下可交换，其减单位后的量也可交换，从二项式定理有 $\exp^*(x+y)=\exp^*(x)*\exp^*(y)$；由互逆性，乘积的卷积对数就是对数之和。

以下取 $B=H$，记
$$
e=\log^*(\operatorname{id}_H),\qquad J=\operatorname{id}_H-u_H.
$$
这不是对单个元素取普通对数，而是对一张线性映射按卷积乘法计算。一次 $J$ 去掉零次部分；第 $m$ 次卷积模拟将输入余乘为 $m$ 份，都去掉零次后再乘回去。

## 13.2 为什么需要余交换

**定理 13.1（Euler 型本原投影）。** 若 $H$ 还余交换，则 $e$ 的像恰是本原子空间
$$
\mathfrak p=\{h\in H:\Delta h=h\otimes1+1\otimes h\},
$$
且在该子空间上 $e$ 为恒等映射。因此 $e\circ e=e$，这里的幂等针对普通映射复合。

**证明。** 设 $\iota_L(h)=h\otimes1$、$\iota_R(h)=1\otimes h$。对任何含幺代数同态 $\alpha:H\to B$，后复合 $\alpha$ 保持卷积及卷积单位，因为它保持目标代数的乘法与单位；因而也保持 (13.1) 的逐次数有限和。特别地，$\Delta,\iota_L,\iota_R$ 都可作这样的后复合。另一方面，在 $\operatorname{Hom}(H,H\otimes H)$ 中，
$$
(\iota_L*\iota_R)(h)=\Delta(h),\qquad
(\iota_R*\iota_L)(h)=\tau\Delta(h),
$$
其中 $\tau$ 交换两个张量因子。余交换使 $\iota_L,\iota_R$ 在卷积中可交换。取卷积对数，于是
$$
\Delta\circ e=\log^*(\Delta)
=\log^*(\iota_L)+\log^*(\iota_R)
=\iota_L\circ e+\iota_R\circ e .
$$
故每个 $e(h)$ 本原。若 $p$ 本原，则 $\varepsilon(p)=0$，且在将 $p$ 余乘为 $m\ge2$ 份时，每一项至少有一个因子 $1$，会被 $J$ 杀掉。因此 $J^{*m}(p)=0$ 对 $m\ge2$，$J(p)=p$，从而 $e(p)=p$。$\square$

例如 $x,y$ 本原时，$\Delta(xy)$ 除首末两项还有 $x\otimes y+y\otimes x$。于是 $J^{*2}(xy)=xy+yx$，更高卷积幂不贡献，故 $e(xy)=(xy-yx)/2$。在交换情形中这个输出为零；在非交换情形中，去除混合项后仍可留下一个交换子。这并不表明 $e$ 保持乘法。

## 13.3 完备代数中，另一种对数连接两类元素

普通直和 $H$ 的群状元只有 $1$：若某个群状元 $g$ 有正的最高次数 $d$，则 $g\otimes g$ 在双次数 $(d,d)$ 处非零，而 $\Delta g$ 的总次数至多 $d$，矛盾。余单位规定常数项为 $1$，排除了其他常数。

若改用次数完备化 $\widehat H=\prod_{d\ge0}H_d$，并在张量积中按总次数完备化，就可以对正次数元素 $p$ 用**普通乘法**取 $\exp(p)$，对常数项为 $1$ 的 $g$ 用普通乘法取 $\log(g)$。在每个次数上二者的和仍有限，依然互逆。若 $p$ 本原，则 $\Delta p=p\otimes1+1\otimes p$，右边两项交换，故
$$
\Delta(\exp p)=\exp(p\otimes1)\exp(1\otimes p)
=(\exp p)\otimes(\exp p).
$$
反之若 $g$ 群状，$\Delta g=(g\otimes1)(1\otimes g)$，这两项也交换，故 $\Delta(\log g)=\log(g)\otimes1+1\otimes\log(g)$。这部分不要求 $H$ 余交换，因为同一式中需要交换的只是分属两个张量槽的元素。它解释了为什么完备化里有新的群状元，也将元素对数与上一节的映射卷积对数分开。

## 习题

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 在以 $x,y,z$ 为本原变量的多项式 Hopf 代数中，精确计算 $J^{*m}(xyz)$ 对 $m=1,2,3$ 的值，并求 $e(xyz)$。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 在以 $x,y$ 为本原生成元的自由结合张量 Hopf 代数中，计算 $e(xy)$ 和 $e(yx)$。用它们说明 $e$ 为投影却不为代数同态。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 取 $H=k[x,y,z]$，$x,y$ 次数为一，$z$ 次数为二，令 $x,y$ 本原，且 $\Delta z=z\otimes1+1\otimes z+x\otimes y$，将 $\Delta$ 按乘法延拓，余单位取常数项。核对 $z$ 上的余结合性，计算 $e(z)$，并说明余交换为何不能从定理 13.1 中去掉。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 在 $\widehat{k[x]}=k[[x]]$ 中令 $x$ 本原。利用第三章的一元本原判据与本章的完备指数，列出所有常数项为一的群状元。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 若 $\phi:H\to H'$ 为连通分次 Hopf 代数之间的分次 Hopf 同态，证明 $\phi e_H=e_{H'}\phi$。这个结论是否需要两边余交换？

</div>

[查看本章题解](SOLUTIONS.md#第十三章)
