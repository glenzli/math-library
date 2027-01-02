# 第五十六章　双曲移位 Laplace 算子的 ζ 行列式与零模极限

利用谱 zeta 函数的解析延拓，可以定义紧双曲三维流形上严格正的移位 Laplace 算子的行列式。本章从轨道热迹计算其体积因子与长度乘积，并在移位参数趋于临界值时分离零模，得到去零模行列式。

## 56.1 谱 zeta 与恒等元的可积延拓

沿用紧连通定向双曲三维流形 $M$，$A=-\Delta_M$，并使用上一章 $s>2,a=s-1,A_s=A+s(s-2)=A+a^2-1$。谱 zeta 函数及其初始 Mellin 表达为

$$
 \zeta_{A_s}(w)=\sum_{j\ge0}(\lambda_j+a^2-1)^{-w}
 =\frac1{\Gamma(w)}\int_0^\infty t^{w-1}e^{-(a^2-1)t}\Theta_M(t)\,dt,
 \qquad\operatorname{Re}w>3/2.
 \tag{56.1}
$$

初始积分由 Weyl 律与正谱保证（对复变量可先取绝对值），且大时间指数因子衰减。定义 zeta 正规化行列式为 $\det_\zeta A_s=\exp(-\zeta_{A_s}'(0))$；需要先证明零点附近正则。

恒等元热项代入 (56.1)，精确地得到

$$
 \zeta_{\rm id}(w)=\frac{|M|}{(4\pi)^{3/2}}
       \frac{\Gamma(w-3/2)}{\Gamma(w)}a^{3-2w}.
 \tag{56.2}
$$

右端就是此部分的亚纯延拓。由于 $1/\Gamma(w)=w+O(w^2)$，且 $\Gamma(-3/2)$ 有限，零点处解析并取值零。

## 56.2 几何热项的 Mellin 积分

记

$$
 H_M(t)=\Theta_M(t)-\frac{|M|e^{-t}}{(4\pi t)^{3/2}}
       =\frac{e^{-t}}{\sqrt{4\pi t}}
          \sum_{[\gamma]\ne[1]}c_\gamma e^{-\ell_\gamma^2/(4t)} .
$$

此项非负。由第五十四章最短长度 $L>0$ 及固定 $t_0>0$ 的收敛性，$0<t<t_0$ 时

$$
 \sum_\gamma c_\gamma e^{-\ell_\gamma^2/(4t)}
 \le e^{-L^2(1/t-1/t_0)/4}\sum_\gamma c_\gamma e^{-\ell_\gamma^2/(4t_0)} .
$$

故 $H_M(t)$ 在短时快于任意幂衰减；当 $t\ge1$ 时 $H_M(t)\le\Theta_M(t)\le\Theta_M(1)$。因此对于 $a>1$，

$$
 \mathcal G(w)=\int_0^\infty t^{w-1}e^{-(a^2-1)t}H_M(t)\,dt
$$

对任意有限复 $w$ 绝对收敛并全纯（局部一致支配任意对 $w$ 的导数）。相应的谱 zeta 几何部分就是 $\mathcal G(w)/\Gamma(w)$，亦在零点正则，而且

$$
 \zeta'_{\rm geom}(0)=\mathcal G(0)
       =\int_0^\infty\frac{e^{-(a^2-1)t}H_M(t)}t\,dt .
 \tag{56.3}
$$

这里不需要在不收敛的参数处逐项延拓闭测地线级数；Mellin 正则化仅作用于恒等项。

## 56.3 移位算子的精确 ζ 行列式

对 (55.6) 的 $\ell$ 求导，由一致绝对收敛得

$$
 \int_0^\infty t^{-3/2}e^{-a^2t-\ell^2/(4t)}dt
       =\frac{2\sqrt\pi}{\ell}e^{-a\ell}.
 \tag{56.4}
$$

通过非负项 Tonelli，把 (56.4) 用于 (56.3) 的闭测地线和：

$$
 \zeta'_{\rm geom}(0)=\sum_{[\gamma]\ne[1]}
                    \frac{c_\gamma}{\ell_\gamma}e^{-a\ell_\gamma}
                    =-\log Z_M(s)
$$

（最后使用 (55.3)）。另一方面，

$$
 \zeta'_{\rm id}(0)=\frac{|M|a^3}{(4\pi)^{3/2}}\Gamma(-3/2)
                  =\frac{|M|a^3}{6\pi},
$$

因为 $\Gamma(1/2)=\sqrt\pi$ 两次递推给 $\Gamma(-3/2)=4\sqrt\pi/3$。二者相加得到实际的正规化行列式：

$$
 \boxed{\det_\zeta(A+s(s-2))
    =\exp\left(-\frac{|M|(s-1)^3}{6\pi}\right)Z_M(s),
    \quad s>2.}
 \tag{56.5}
$$

注意体积指数为负，且三次幂是 $s-1$ 而非 $s$。上一章的预解差也提供一致性检验：对 $\log\det_\zeta A_s$ 以移位参数 $c=s(s-2)$ 求导，右侧给 $-|M|a/(4\pi)+(Z_M'/Z_M)/(2a)$；在两个参数处相减，恰好为 (55.7)。这里只将该一致性作为从精确公式得出的计算，不把单个正规化导数误称为普通预解迹。

## 56.4 零模分离与 $s\downarrow2$ 的极限

$M$ 连通紧致，$A$ 的零模恰为常数，谱序列为 $0=\lambda_0<\lambda_1\le\lambda_2\le\cdots$（重数计入）。令 $c=s(s-2)>0$。定义扣除零模后的谱 zeta 函数 $\zeta_{c,+}(w)=\sum_{j\ge1}(\lambda_j+c)^{-w}$（先在 $\operatorname{Re}w>3/2$），则

$$
 \zeta_{A_s}(w)=c^{-w}+\zeta_{c,+}(w),\qquad
 \det_\zeta A_s=c\exp(-\zeta'_{c,+}(0)).
 \tag{56.6}
$$

我们证明 $\zeta'_{c,+}(0)\to\zeta'_{0,+}(0)$，而不是直接假设无穷谱乘积连续。记 $\Theta_+(t)=\Theta_M(t)-1$，$C=|M|/(4\pi)^{3/2}$。由热迹精确式及短时指数衰减，$\Theta_+(t)=Ct^{-3/2}+O(t^{-1/2})$ 在短时成立；大时间它按第一正本征值指数衰减。因此 $c=0$ 的正谱 zeta 在零点有解析延拓：把短时热迹减去 $Ct^{-3/2}e^{-t}-1$，余项指数小，显式减去部分积分给一系列简单极点（特别是减去常数项只造成 $1/w$，被 $1/\Gamma(w)$ 抵消）。

比较 $c>0$ 与 $c=0$，初始半平面上有

$$
 \zeta_{c,+}(w)-\zeta_{0,+}(w)
 =\frac1{\Gamma(w)}
 \int_0^\infty t^{w-1}(e^{-ct}-1)\Theta_+(t)\,dt .
$$

对 $0<c\le1$，短时被积函数中的热因子差为

$$
 (e^{-ct}-1)\Theta_+(t)=-cCt^{-1/2}+O(ct^{1/2}).
$$

在 $0<t<1$ 减去首项，得到

$$
 \zeta_{c,+}(w)-\zeta_{0,+}(w)=\frac1{\Gamma(w)}
      \left[-\frac{cC}{w-1/2}+J_c(w)\right],
$$

其中 $J_c$ 为减去首项后的短时积分和原大时间积分之和。短时余项在 $\operatorname{Re}w>-1/2$ 内局部一致给 $O(c)$，大时间也由 $|e^{-ct}-1|\le ct$ 和谱隙给 $O(c)$，所以 $J_c$ 在零点附近全纯且局部一致 $O(c)$。取零点导数，得到 $\zeta'_{c,+}(0)-\zeta'_{0,+}(0)=O(c)$，完成连续性核验。

设 $\det'_\zeta A=\exp(-\zeta'_{0,+}(0))>0$。由 (56.5)、(56.6) 得到收敛半平面实轴端点极限

$$
 \boxed{\lim_{s\downarrow2}\frac{Z_M(s)}{s(s-2)}
       =\exp(|M|/(6\pi))\,\det'_\zeta A .}
 \tag{56.7}
$$

所以尽管 $A$ 的完整行列式不能去掉零模而直接当作非零量使用，长度乘积在接近 $s=2$ 时有精确的线性消失尺度。这里仅证明从绝对收敛域沿实轴的极限，并未宣称已证明复平面全局解析延拓或其所有零点分类。

## 56.5 同体积比较

若另一个同类型紧连通流形 $M'$ 与 $M$ 体积相同，(56.5) 直接消去体积项：

$$
 \frac{\det_\zeta(A+s(s-2))}
      {\det_\zeta(A'+s(s-2))}=\frac{Z_M(s)}{Z_{M'}(s)}.
$$

由 (56.7) 取 $s\downarrow2$，得到去零行列式之比也是右侧极限。若 Laplace 谱相同，则体积与所有移位行列式均相同，式 (55.3) 的整个收敛域乘积也相同。反过来若体积与乘积相同，则对数导数的差迹公式相同，或者直接对 (55.3) 的指数和剥离最短项，恢复相同的每个长度总权；热迹恒等式给全谱相同。这给出了一个谱与带权闭测地数据的等价描述，不必额外宣称能恢复单条轨迹的角。

## 习题

<div data-mb-exercise="ch56-ex01">

**练习 56.1。** 利用 Gamma 递推独立计算 (56.2) 的零点导数，解释为什么是正系数 $|M|a^3/(6\pi)$，而行列式体积指数为负。

</div>

<div data-mb-exercise="ch56-ex02">

**练习 56.2。** 从 (55.6) 对 $\ell$ 求导得到 (56.4)，并指出其在行列式对数的几何项中产生的长度分母。

</div>

<div data-mb-exercise="ch56-ex03">

**练习 56.3。** 对 (56.5) 的对数以 $c=s(s-2)$ 求导，验证两个参数处的差与 (55.7) 一致。

</div>

<div data-mb-exercise="ch56-ex04">

**练习 56.4。** 从 (56.7) 求 $\lim_{s\downarrow2}Z_M(s)/(s-2)$。若两流形同体积，其去零行列式的比如何通过该极限求得？

</div>

<div data-mb-exercise="ch56-ex05">

**练习 56.5。** 说明若同体积的两个流形对所有实 $s>2$ 的 $Z_M(s)$ 一致，则对应 Laplace 谱连同重数一致；写出利用指数和的唯一性到热迹，再到谱的两个步骤。

</div>

[查看本章题解](SOLUTIONS.md#第五十六章)
