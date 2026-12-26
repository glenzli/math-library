# 习题解答

## 第一章　从万有导子到穿孔直线的留数

<div data-mb-solution="adr-localized-derivation-answer" data-mb-for="adr-localized-derivation">

**解答 1.1。** 乘法规则先确定 $D(P(t))=P'(t)m$，再由 $(t-2)(t-2)^{-1}=1$ 确定 $D((t-2)^{-1})=-(t-2)^{-2}m$。两者生成 $A$，所以至多有一个这样的导子。令 $D(f)=f'm$，命题 1.2 的分式求导公式保证它与任意分式表示无关，且是 $k$-线性并满足乘法规则。对题中分式应用此公式可得

$$
D\!\left(\frac{t+1}{t-2}\right)=\frac{(t-2)-(t+1)}{(t-2)^2}m=-\frac{3}{(t-2)^2}m.
$$

</div>

<div data-mb-solution="adr-two-poles-primitive-answer" data-mb-for="adr-two-poles-primitive">

**解答 1.2。** 写 $(2t-1)/((t-1)(t+2))=a/(t-1)+b/(t+2)$。清分母后令 $t=1$ 和 $t=-2$，分别得到 $3a=1$ 与 $-3b=-5$。所以 $a=1/3$、$b=5/3$，将它们代回所得线性分子确为 $2t-1$。其余项没有简单极点，两个留数即为 $1/3$、$5/3$。减去 $a\,dt/(t-1)+b\,dt/(t+2)$ 后，余下 $((t-1)^{-2}+2t)dt$，它是 $-(t-1)^{-1}+t^2$ 的微分。这个原函数属于题设的局部化环，因为 $(t-1)^{-1}=(t+2)/((t-1)(t+2))$。

</div>

<div data-mb-solution="adr-infinity-sign-answer" data-mb-for="adr-infinity-sign">

**解答 1.3。** 代入 $t=1/s$ 与 $dt=-s^{-2}ds$ 后得到

$$
\eta=\left(-\frac{2}{1-s}+\frac{3}{1+2s}\right)\frac{ds}{s}.
$$

括号中两项都在 $s=0$ 正则，其和在 $s=0$ 的值为 $-2+3=1$。因此无穷远留数为 $1$，且极点恰为一阶。两个有限留数分别为 $2$ 和 $-3$，它们的和为 $-1$，与无穷远留数相加为零。

</div>

<div data-mb-solution="adr-laurent-power-answer" data-mb-for="adr-laurent-power">

**解答 1.4。** $t^m$ 是单位，其逆为 $t^{-m}$，故环映射对任意整数 $m$ 均良定义。对负指数可先用 $d(t^{-1})=-t^{-2}dt$，再按正整数幂的乘法规则求导，因此统一有 $d(t^m)=m t^{m-1}dt$。给定的拉回把 $df(u)$ 送到 $d(f(t^m))$，可逐个 Laurent 幂验证，故它在取商后诱导上同调映射。由于 $H^1$ 的两端分别由 $[du/u]$ 与 $[dt/t]$ 生成，公式

$$
[du/u]\longmapsto [t^{-m}d(t^m)]=m[dt/t]
$$

确定整个映射。$m=-2$ 时为乘以 $-2$，$m=0$ 时 $u$ 拉回为常数 $1$，一形式全被送到零。

</div>

<div data-mb-solution="adr-positive-characteristic-laurent-answer" data-mb-for="adr-positive-characteristic-laurent">

**解答 1.5。** 记 $B=k[t,t^{-1}]$。复形仍是 $B\xrightarrow{d}B\,dt$，因为秩一微分模的计算与特征无关。第 $m$ 个 Laurent 幂的导数为 $m t^{m-1}dt$，各 $m$ 对应不同指数。因而核是由 $p\mid m$ 的幂张成的环 $C=k[t^p,t^{-p}]$，这是 $H^0_{\mathrm{dR}}$。若 $p\nmid m$，系数 $m$ 在 $k$ 中可逆，$t^{m-1}dt$ 是全微分。若 $p\mid m$，这一幂的系数在所有全微分中都为零。所以 $H^1_{\mathrm{dR}}$ 有一组 $k$-基 $[t^{p j-1}dt]$（$j\in\mathbb Z$）。由 $dC=0$ 可知 $d$ 对 $C$ 线性，这组基也表明 $H^1_{\mathrm{dR}}=C\cdot[dt/t]$，是秩一自由 $C$-模。$t^{p-1}dt$ 在 $t=0$ 的留数为零，却是上述基向量之一，故没有 Laurent 原函数。

</div>

## 第二章　射影直线的二次类为何来自重叠处

<div data-mb-solution="adr-form-difference-answer" data-mb-for="adr-form-difference">

**解答 2.1。** 将 $s=t^{-1}$、$ds=-t^{-2}dt$ 代入第二项，再减去第一项，得到

$$
\delta((t^2+1)dt,(2s^2-s+3)ds)
=\left(-2t^{-4}+t^{-3}-3t^{-2}-t^2-1\right)dt.
$$

若一份全局一形式的局部表达为 $f(t)dt$ 与 $g(s)ds$，相容性要求 $f(t)=-t^{-2}g(t^{-1})$。左边的指数均为非负整数，右边若有非零项则指数至多为 $-2$。Laurent 展开唯一，故 $f=g=0$，两个局部截面均为零。

</div>

<div data-mb-solution="adr-degree-one-boundary-answer" data-mb-for="adr-degree-one-boundary">

**解答 2.2。** 有 $\omega_\infty|_W=-3t^{-4}dt$，所以 $\delta(\omega_0,\omega_\infty)=(-3t^{-4}-2t)dt$，恰好等于 $dh$。这验证了 $D^1(\omega_0,\omega_\infty,h)=0$。取 $f=t^2$、$g=s^3+4$ 可分别得到 $df=\omega_0$ 与 $dg=\omega_\infty$，而 $\delta(f,g)=t^{-3}+4-t^2=h$，所以三元组等于 $D^0(t^2,s^3+4)$。

</div>

<div data-mb-solution="adr-representative-reduction-answer" data-mb-for="adr-representative-reduction">

**解答 2.3。** 由定理 2.3 可用 $t^{-1}dt$ 的系数求类，得到 $2[dt/t]$。取 $\omega_0=-3t^2dt$、$\omega_\infty=4s\,ds$、$h=0$，则

$$
D^1(-3t^2dt,4s\,ds,0)=\big(-4t^{-3}+3t^2\big)dt.
$$

右侧正是原一形式减去 $2dt/t$，给出所需的边界。

</div>

<div data-mb-solution="adr-reordered-cech-answer" data-mb-for="adr-reordered-cech">

**解答 2.4。** 按新顺序，差映射变为 $\delta'(b,a)=a|_W-b|_W=-\delta(a,b)$。令 $T^{0,q}(a,b)=(b,a)$、$T^{1,q}(h)=-h$，其中后一式中的 $h$ 表示重叠处的任意 $q$-形式。于是 $\delta'T^{0,q}=T^{1,q}\delta$。交换两项和取负均与 $d$ 交换，又保留 Čech 次数，所以 $T$ 与两个总微分交换。再交换一次就回到原顺序，说明 $T$ 是同构。原生成元在 $C^{1,1}$ 由 $dt/t$ 代表，故经 $T$ 变成 $-dt/t$。因为 $ds/s=-dt/t$，它在新顺序下可写为 $ds/s$。

</div>

<div data-mb-solution="adr-projective-power-pullback-answer" data-mb-for="adr-projective-power-pullback">

**解答 2.5。** 在目标的两张图上分别用 $t'$ 和 $s'$ 作坐标。定义拉回 $t'\mapsto t^m$、$s'\mapsto s^m$。它们在重叠处相容，因为 $(t^m)^{-1}=(t^{-1})^m=s^m$。同时 $D(t^m)=D(t)$、$D(s^m)=D(s)$，所以局部态射在恰当的交上黏合，给出题中的齐次坐标公式。一形式按 $d(t')\mapsto d(t^m)$ 及 $d(s')\mapsto d(s^m)$ 拉回。这个拉回与微分及限制交换，因而也与 $D$ 交换并诱导总上同调映射。在 $C^{1,1}$ 中，$dt'/t'$ 拉回为 $(t^m)^{-1}d(t^m)=m\,dt/t$，故 $H^2_{\mathrm{dR}}$ 上作用为乘以 $m$。

</div>
