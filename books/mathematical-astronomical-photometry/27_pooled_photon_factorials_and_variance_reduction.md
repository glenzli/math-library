# 第二十七章　知道总光子数后，分曝光标签还提供信息吗

[第二十六章](26_split_exposure_covariance_estimator_and_finite_sample_variance.md)说明，同一视场两次曝光的交叉协方差能够消掉单次光子噪声的均值项。可是若两次曝光完全等价，只是时间不同，一个光子落进第一张还是第二张主要是一份额外的随机标记。把这份随机标记平均掉，就可以用总光子计数保留无偏性，同时减少误差。

## 27.1　把样本协方差按总计数条件平均

沿用前章条件模型，额外假定两次曝光背景同为 $B$，响应完全相同。记 $T=t_1+t_2$、$S_i=C_{i1}+C_{i2}$、$L_i=J_i+B$。条件于 $J_i$，$S_i$ 为均值 $TL_i$ 的 Poisson 变量；对于 $s\ge0$ 且给定条件事件有正概率，
$$
      \mathcal L(C_{i1}\mid S_i=s,J_i)
                   =\operatorname{Bin}(s,t_1/T).
 \tag{27.1}
$$
由两个 Poisson 质量之积除以总和的 Poisson 质量可直接得出该式。右端不含 $J_i$，所以去掉给定 $J_i$ 后仍成立。$L_i=0$ 的条件情形只允许 $s=0$，仍与式子一致。因此读到总计数后，按两个时段拆开的随机比例在这个模型中不再携带额外的源强信息。

不影响协方差的常量背景先不减掉。在 (26.3) 的代数恒等式里使用原率读数 $C_{i1}/t_1,C_{i2}/t_2$ 仍然成立。由 (27.1) 给
$$
 \mathbb E(C_{i1}/t_1\mid S_i)=S_i/T,\qquad
 \mathbb E(C_{i1}C_{i2}/(t_1t_2)\mid S_i)=S_i(S_i-1)/T^2 .
$$
第二项是二项分配中一颗进第一张、另一颗进第二张的有序光子对数的期望。不同视场在给定全部总计数以后，分配仍独立，因为分别依赖各自的条件分布。因此
$$
 \widehat V_{\rm pool}=\mathbb E(\widehat V\mid S_1,\ldots,S_n)
   =\frac1{nT^2}\sum_i S_i(S_i-1)
        -\frac1{n(n-1)T^2}\sum_{i\ne j}S_iS_j
   =\frac{s_S^2-\bar S}{T^2},
 \tag{27.2}
$$
其中 $s_S^2=(n-1)^{-1}\sum_i(S_i-\bar S)^2$。条件平均保留 $\mathbb E\widehat V_{\rm pool}=\sigma^2$，并由全方差公式给 $\operatorname{Var}(\widehat V_{\rm pool})\le\operatorname{Var}(\widehat V)$。这里用的是一次具体的 Rao–Blackwell 改进，即对可观测总量作条件平均；没有声称所有无偏估计中它一定最优。式子也适用于一张时间为 $T$ 的等效曝光，只要它满足同样的 Poisson 条件模型。

## 27.2　合并究竟省掉多少方差

令 $L=J+B$、$m=\mathbb E L$、$D=L-m$、$\sigma^2=\operatorname{Var}(L)$（与源方差相同）。单组写
$$
                    Z=S/T-m,\qquad U=Z^2-S/T^2 .
$$
$\mathbb E Z=0$，$\operatorname{Var}(Z)=v=\sigma^2+m/T$。给定 $L$，置 $\xi=S-TL$，则
$$
                 U=D^2+\frac{2D}{T}\xi+\frac{\xi^2-\xi-TL}{T^2}.
$$
中心化 Poisson 计数的二、三阶矩都是 $TL$，四阶矩是 $TL+3(TL)^2$；可由 $\mathbb E(e^{t\xi}\mid L)=\exp[TL(e^t-1-t)]$ 求导。由此 $\xi$ 与 $\xi^2-\xi-TL$ 在给定 $L$ 时不相关，后者条件方差为 $2(TL)^2$。因此
$$
    \mathbb E(U\mid L)=D^2,\qquad
    \operatorname{Var}(U)=\mathbb ED^4-\sigma^4
                       +\frac4T\mathbb E(D^2L)+\frac2{T^2}\mathbb E L^2.
 \tag{27.3}
$$

**命题 27.1（合并计数的有限样本方差）。** 有
$$
     \operatorname{Var}(\widehat V_{\rm pool})
        =\frac{\operatorname{Var}(U)}{n}
            +\frac{2(\sigma^2+m/T)^2}{n(n-1)} .
 \tag{27.4}
$$
若拆成的两份曝光等长，则分曝光估计与合并估计的方差差值恰为
$$
      \operatorname{Var}(\widehat V)-\operatorname{Var}(\widehat V_{\rm pool})
          =\frac{2\mathbb E L^2}{nT^2}
                 +\frac{2m^2}{n(n-1)T^2}.
 \tag{27.5}
$$

**证明。** 将 (27.2) 的样本方差用中心化变量 $Z_i$ 写开，得到
$\widehat V_{\rm pool}=n^{-1}\sum_iU_i-[n(n-1)]^{-1}\sum_{i\ne j}Z_iZ_j$。与 (26.3) 一样，跨样本项与单样本项不相关；计算跨样本平方时，同序和反序的两种配对均各给 $n(n-1)v^2$，得到 (27.4)。在等长拆分下，(26.4) 中 $v_x=v_y=\sigma^2+2m/T$，且 $m_{22}-\sigma^4=\mathbb ED^4-\sigma^4+(4/T)\mathbb E(D^2L)+(4/T^2)\mathbb E L^2$。与 (27.3)–(27.4) 相减即为 (27.5)。$\square$

同一源场总量的波动 $\mathbb ED^4-\sigma^4$ 不会因保留或丢失曝光标签而消失。改进主要体现在纯计数部分，以及估计样本均值造成的小修正项。若 $m>0$，(27.5) 为严格正；若星源与背景都没有，所有读数恒零，等号自然成立。若背景在两次曝光不一样，给定 $J$ 和总计数的分箱概率变成 $t_1(J+B_1)/[t_1(J+B_1)+t_2(J+B_2)]$，通常依赖 $J$；此时不能只凭总曝光时间和总计数机械套用上述去标签方差比较。

**例：一样的三组总计数能给出正值或负值。** 取 $n=3,T=2$。若总计数为 $(0,2,4)$，样本方差为四、均值为二，合并估计为 $1/2$；若总计数为 $(1,1,1)$，样本方差为零、均值为一，合并估计为 $-1/4$。第二组不能解释成真实星源方差为负；它只是指出在这一小样本上扣除的 Poisson 项比观察到的样本涨落更大。直接把负值截为零会改变无偏性质。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1　条件分箱的有序光子对。** 给定总计数 $s$，直接用一个由 $s$ 个独立 Bernoulli 变量组成的模型得出 $\mathbb E[C_1C_2\mid S=s]$；说明为何不是 $s^2t_1t_2/T^2$。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2　两个视场，手算合并估计。** 令总计数为 $S_1=a,S_2=b$、总曝光时间为 $T$。将 (27.2) 写成关于 $a-b$ 和 $a+b$ 的式子，并求 $a=b>0$ 时的值。

</div>

<div data-mb-exercise="ch27-ex03">

**27.3　纯光子噪声情形下，省下一半。** 假定 $L=L_0>0$ 恒定。比较均分两曝的交叉估计与合并估计的方差，求二者的比例。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4　为什么按零截断有上移偏差。** 取修正估计 $\max(0,\widehat V_{\rm pool})$。若在给定总体模型下有正概率使原估计严格为负，证明修正估计的期望严格大于真实方差。

</div>

<div data-mb-exercise="ch27-ex05">

**27.5　背景不同，标签仍然有作用。** 若 $B_1\ne B_2$、$t_1,t_2>0$，求给定 $J$ 的分箱参数关于 $J$ 的导数，说明在总均值为正的区域上它一般不能由 $t_1/T$ 代替。

</div>

[查看习题解答](SOLUTIONS.md#第二十七章)
