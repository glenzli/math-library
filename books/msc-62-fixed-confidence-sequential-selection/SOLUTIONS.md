# 习题解答

<div data-mb-solution="solve-fixedseq-ch01-ex01" data-mb-for="fixedseq-ch01-ex01">

**习题 1.1 解。** 要让 $2e^{-mw_m^2/(2\sigma^2)}=\delta 2^{-m}/k$，可取

$$
w_m=\sigma\sqrt{\frac2m\log\frac{2k\,2^m}{\delta}}
=\sigma\sqrt{2\log2+\frac2m\log\frac{2k}{\delta}}.
$$

对 $i,m$ 的错误额度求和恰为 $\delta$，故联合覆盖概率仍至少为 $1-\delta$。但这次 $w_m$ 趋于 $\sigma\sqrt{2\log2}$。当 $\sigma=1$，两条确定序列的样本均值差始终为 $1$，而 $2w_m\ge2\sqrt{2\log2}>1$。较低组的上端达不到严格淘汰所需的位置，程序每轮都保留两组，因而不会停止。额度可和保证了覆盖，半宽的缩小还关系到能否分辨固定的差距。

</div>

<div data-mb-solution="solve-fixedseq-ch01-ex02" data-mb-for="fixedseq-ch01-ex02">

**习题 1.2 解。** 第一轮的最大下端是 $2w_1$。三组的上端依次是 $4w_1,2w_1,w_1$，因此前两组留下，其中第二组恰在保留边界。第三组因 $w_1<2w_1$ 被淘汰。

第二轮两组的下端是 $-w_2,-4w_2$，最大者是 $-w_2$。第二组上端为 $-2w_2<-w_2$，所以本轮淘汰第二组并返回第一组。两轮分别读取三条与两条记录，总数为五。

</div>

<div data-mb-solution="solve-fixedseq-ch01-ex03" data-mb-for="fixedseq-ch01-ex03">

**习题 1.3 解。** 对第 $i$ 组取

$$
w_{i,m}=\sigma_i\sqrt{\frac2m\log\frac{2m(m+1)}{\delta_i}}.
$$

两侧尾界给每一个前缀的误差至多 $\delta_i/[m(m+1)]$。先对 $m$、再对 $i$ 用并集上界，总失败概率至多 $\sum_i\delta_i\le\delta$。在联合覆盖事件上，对于仍在场的真实最优者 $b$，所有下端至多为 $\mu_b$，$b$ 的上端至少为 $\mu_b$，所以它逐轮保留。

对于在场的对手 $i$，联合事件给 $U_i(m)\le\mu_i+2w_{i,m}$、$L_b(m)\ge\mu_b-2w_{b,m}$。若 $\Delta_i>2(w_{i,m}+w_{b,m})$，这两个界严格分开，故 $U_i(m)<L_b(m)\le L_{\max}(m)$，对手本轮即被淘汰。

</div>

<div data-mb-solution="solve-fixedseq-ch01-ex04" data-mb-for="fixedseq-ch01-ex04">

**习题 1.4 解。** 在联合覆盖事件 $E$ 上，若一轮后只剩一个，留下的一定是第一组。故错返下标的事件包含在 $E^{\mathrm c}$ 中，无条件概率至多是 $\delta$。

记 $D=X_{1,1}-X_{2,1}$，则 $D\sim N(\Delta,2)$。第二组被返回当且仅当 $D<-2w_1$，第一组被返回当且仅当 $D>2w_1$，否则尚未选出。所以给定已返回一个下标时，选错概率为

$$
\frac{\Phi((-2w_1-\Delta)/\sqrt2)}
{\Phi((-2w_1-\Delta)/\sqrt2)+1-\Phi((2w_1-\Delta)/\sqrt2)},
$$

其中 $\Phi$ 是标准正态分布函数。当 $\Delta\downarrow0$，分母的两个概率都趋于同一个正数 $\Phi(-\sqrt2\,w_1)$，条件错误率趋于 $1/2$。事件“错返”的无条件保证不直接给出相同的条件保证。

</div>

<div data-mb-solution="solve-fixedseq-ch01-ex05" data-mb-for="fixedseq-ch01-ex05">

**习题 1.5 解。** 题中 $w_m^2=2\log(24m(m+1))/m$。这个数对整数 $m\ge1$ 递减，因为把 $m$ 延伸为 $x\ge1$，$\log(24x(x+1))/x$ 的导数分子为

$$
1+\frac{x}{x+1}-\log(24x(x+1))<2-\log48<0
$$

而分母为 $x^2>0$。从公式算得 $4w_1\approx11.13<12$、$4w_6\approx6.073>6$、$4w_7\approx5.738<6$。所以两名对手的轮次上界分别是 $1$ 和 $7$，真实最优组至多用 $M=7$ 条，总数至多 $7+1+7=15$。若最长七轮里一直测三组，则共需 $21$ 条。在这组差距下，定理的读数上界因能提前淘汰明显劣者而少了六条。

</div>
