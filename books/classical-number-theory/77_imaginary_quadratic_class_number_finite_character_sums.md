# 第七十七章　虚二次域的有限类数和：用原始 Gauss 变换消去无穷 L 级数

前面建立了二次数域的 Dedekind zeta 分解，以及由理想计数得到的解析类数公式。这已经将虚二次类数变为一个原始二次特征标的一阶 L 值。然而 L 值最初仍是一个无穷级数。本章证明任意导子的原始特征标的 Gauss 变换公式，并利用奇二次特征标与正弦 Fourier 级数，将虚二次域的一阶 L 值压缩为一个有限的整数加权和。由此可以只使用有限个 Kronecker 符号就精确计算虚二次类数。

## 77.1 二次类数公式与原始特征标的奇偶性

设 $d<0$ 为无平方因子整数，$K=\mathbb Q(\sqrt d)$，其带符号的实际判别式为
$$
 D=\begin{cases}d,&d\equiv1\pmod4,\\4d,&d\not\equiv1\pmod4.\end{cases}
$$
令 $q=|D|$。由第六十一、六十二章证明的二次圆分嵌入及最小导子判据，$K\subseteq K_q$，其对应的非平凡二次特征标为 $\chi_D$，原始导子恰为 $q$。将它延伸为全整数上的 Dirichlet 特征标时，若 $\gcd(a,q)>1$ 则 $\chi_D(a)=0$，其余值为 $\pm1$。按照第六十二章，它恰为 Kronecker 符号 $(D/a)$（正整数处的取值）。

因为 $d<0$，复共轭在 $\sqrt d$ 上变号。圆分域中的复共轭由模 $q$ 单位指数 $-1$ 表示，而构造的二次特征标刻画 $\sqrt d$ 上的变号。所以
$$
 \chi_D(-1)=-1 .
 \tag{77.1}
$$
因此虚二次特征标是奇特征标。它在 $U(q)$ 上非平凡，故在一个完整模数周期上的函数值之和为零。

记 $h_K$ 为理想类数，$w_K=|\mu(K)|$ 为单位根数。由二次数域的 zeta 分解与第七十四章解析类数极限，得
$$
 \lim_{u\downarrow1}(u-1)\zeta_K(u)=L(1,\chi_D)
 =\frac{2\pi h_K}{w_K\sqrt q}.
 \tag{77.2}
$$
这里使用 $\zeta_K(u)=\zeta(u)L(u,\chi_D)$ 和 $\lim_{u\downarrow1}(u-1)\zeta(u)=1$；非平凡特征标的 $L(1,\chi_D)$ 存在，由周期和为零、Dirichlet 部分求和可得（第七十五章的同一收敛论证适用于任意有限模数）。因为虚二次域的单位自由秩为零，调节子取一。单位根数通常为二，仅 $D=-3$ 时为六、$D=-4$ 时为四。

特别 $L(1,\chi_D)>0$。接下来要把它计算为有限求和，而不需要先证明一般 Dirichlet L 函数的解析延拓。

## 77.2 任意模数的原始特征标 Gauss 变换

设 $\chi$ 为模 $q>1$ 的原始特征标（故不能从 $q$ 的任何真因子提升而来），令
$$
 \zeta=e^{2\pi i/q},\qquad
 \tau(\chi)=\sum_{a=0}^{q-1}\chi(a)\zeta^a,\qquad
 T_\chi(k)=\sum_{a=0}^{q-1}\chi(a)\zeta^{ak}.
$$
对于素数模数，第七十五章已经证明 $T_\chi(k)$ 的显式变换；对合数模数，真正新增的难点是当 $k$ 不是单位时，需要利用原始性来证明变换仍然为零。

**定理。** 对任意整数 $k$，
$$
 \boxed{T_\chi(k)=\overline{\chi(k)}\tau(\chi),\qquad
          |\tau(\chi)|=\sqrt q.}
 \tag{77.3}
$$

**证明。** 若 $\gcd(k,q)=1$，乘以 $k$ 是全部模 $q$ 余类的置换。换元 $b=ak$ 得 $\chi(a)=\chi(b)\overline{\chi(k)}$（若 $a$ 非单位，双方都为零），直接得到第一式。

若 $\gcd(k,q)=g>1$，令 $m=q/g$，所以 $m\mid q$ 且 $m<q$。由导子下降定理，原始特征标不能下降到 $U(m)$，因此它在约化映射 $U(q)\to U(m)$ 的核上不平凡。于是存在模 $q$ 的单位 $c$，满足 $c\equiv1\pmod m$ 并且 $\chi(c)\ne1$。由于 $mk$ 是 $q$ 的倍数，$k(c-1)\equiv0\pmod q$，所以 $\zeta^{ack}=\zeta^{ak}$。乘以 $c$ 仍然置换全部模 $q$ 余类，故
$$
 T_\chi(k)=\sum_a\chi(ac)\zeta^{ack}
          =\chi(c)T_\chi(k).
$$
因 $\chi(c)\ne1$，有 $T_\chi(k)=0$；而 $\chi(k)=0$，第一式也成立。

最后展开有限加法 Fourier 的平方和，利用单位根正交性：
$$
 \begin{aligned}
 \sum_{k=0}^{q-1}|T_\chi(k)|^2
 &=\sum_{a,b=0}^{q-1}\chi(a)\bar\chi(b)
                   \sum_{k=0}^{q-1}\zeta^{(a-b)k}\\
 &=q\sum_{a=0}^{q-1}|\chi(a)|^2
  =q\varphi(q).
 \end{aligned}
$$
另一方面第一式说明左边恰为 $\varphi(q)|\tau(\chi)|^2$，故 $|\tau(\chi)|^2=q$，完成证明。证毕。

若 $\chi$ 取实值，则复共轭作用满足
$$
 \overline{\tau(\chi)}
 =\sum_a\chi(a)\zeta^{-a}
 =\chi(-1)\tau(\chi).
 \tag{77.4}
$$
于是实偶特征标的 Gauss 和为实数，实奇特征标的 Gauss 和为纯虚数。本章不需要进一步选择它的具体正负号，因为最终类数公式只涉及一个有限和的绝对值。

## 77.3 正弦 Fourier 级数的 Abel 极限

对实数 $0<\theta<2\pi$、$0<r<1$，有绝对收敛幂级数
$$
 \sum_{k=1}^\infty\frac{r^k e^{ik\theta}}k
 =-\log(1-r e^{i\theta}).
$$
这里使用在单位圆盘中从零处确定的对数分支；因为 $1-r e^{i\theta}$ 的实部为正，复对数可沿当前径向连续选取为实部 $\log|1-r e^{i\theta}|$ 加主辐角的虚倍。取虚部，
$$
 \sum_{k=1}^\infty\frac{r^k\sin(k\theta)}k
 =-\arg(1-r e^{i\theta}).
$$
当 $r\uparrow1$ 时，$1-e^{i\theta}=-2i e^{i\theta/2}\sin(\theta/2)$，且 $\sin(\theta/2)>0$，主辐角为 $\theta/2-\pi/2\in(-\pi/2,\pi/2)$。因此
$$
 \boxed{\lim_{r\uparrow1}
 \sum_{k=1}^\infty\frac{r^k\sin(k\theta)}k
 =\frac{\pi-\theta}{2}.}
 \tag{77.5}
$$
这个公式还可以解释为通常正弦级数的和，但本章只需要它的 Abel 极限，因此不会在 $\theta=0$ 或 $2\pi$ 处错误使用。我们之后选择 $\theta=2\pi a/q$，$1\le a<q$，自然满足严格不等式。

## 77.4 将一阶 L 值变成有限整数和

取 $\chi=\chi_D$ 为虚二次原始特征标，实值且奇。对任意整数 $k$，
$$
 \begin{aligned}
 \sum_{a=1}^{q-1}\chi(a)\sin(2\pi ak/q)
 &=\frac{T_\chi(k)-T_\chi(-k)}{2i}\\
 &=\frac{\tau(\chi)\chi(k)}i.
 \end{aligned}
 \tag{77.6}
$$
因为 $\chi$ 为实值，(77.3) 中的共轭不改变它；又 $\chi(-k)=-\chi(k)$（包含非单位的零值），故两个指数和互为负数。

对 $0<r<1$，将 (77.6) 乘以 $r^k/k$ 后对 $k\ge1$ 求和，通过绝对收敛交换内外求和：
$$
 \sum_{a=1}^{q-1}\chi(a)
       \sum_{k=1}^\infty\frac{r^k\sin(2\pi ak/q)}k
 =\frac{\tau(\chi)}i
       \sum_{k=1}^\infty\frac{r^k\chi(k)}k .
$$
左边只有有限个 $a$，可逐个利用 (77.5) 令 $r\uparrow1$；右边由于 $\sum_k\chi(k)/k$ 收敛，由 Abel 极限定理趋于 $\tau(\chi)L(1,\chi)/i$（上一章已给出对收敛级数的 Abel 极限证明）。所以
$$
 \sum_{a=1}^{q-1}\chi(a)\left(\frac\pi2-\frac{\pi a}q\right)
   =\frac{\tau(\chi)}i L(1,\chi).
$$
非平凡特征标整周期和为零，故常数项消去。记整数
$$
 S_D=\sum_{a=1}^{q-1}a\chi_D(a),
$$
得到
$$
 -\frac\pi q S_D=\frac{\tau(\chi_D)}i L(1,\chi_D).
 \tag{77.7}
$$
取绝对值，并利用 $|\tau(\chi_D)|=\sqrt q$、(77.2) 的 L 值正性，
$$
 L(1,\chi_D)=\frac{\pi|S_D|}{q^{3/2}}.
 \tag{77.8}
$$

**定理（虚二次类数有限和公式）。** 设 $D<0$ 为二次数域的实际判别式，$q=|D|$，则
$$
 \boxed{h_K=\frac{w_K}{2q}
           \left|\sum_{a=1}^{q-1}a\left(\frac Da\right)\right|.}
 \tag{77.9}
$$

**证明。** 将两种一阶 L 值表达 (77.2)、(77.8) 相等，消去 $\pi$ 与 $q$ 的因子即可。由于 $h_K>0$，有限和不可能为零。证毕。

此式不需确定二次 Gauss 和的精确符号，绝对值已经足以给出正确类数。若进一步证明 $S_D<0$，也可将它写成常见的带固定负号的版本；本章的证明没有偷偷假定那个更强的符号事实。

## 77.5 例子：完全有限的虚二次类数计算

- 当 $D=-3$ 时，非零特征值为 $\chi(1)=1,\chi(2)=-1$，故 $S_D=-1$，$w_K=6,q=3$，公式得 $h_K=1$。
- 当 $D=-4$ 时，非零特征值为 $\chi(1)=1,\chi(3)=-1$，故 $S_D=-2$，$w_K=4,q=4$，类数仍为一。
- 当 $D=-20$ 时，模二十单位类中的正值集合为 $\{1,3,7,9\}$，负值集合为 $\{11,13,17,19\}$。因此 $S_D=20-60=-40$，$w_K=2,q=20$，故类数为二，与第七十三章由 Minkowski 界和不可主范数二理想的独立计算吻合。
- 当 $D=-23$ 时，$\chi_D$ 的导子二十三且仅有一个非平凡二次特征标，故它就是模二十三 Legendre 符号。将 $1,\ldots,11$ 的平方模二十三求余，得到正值集合
$$
 \{1,2,3,4,6,8,9,12,13,16,18\},
$$
其和为九十二；所有非零余类之和为 $1+\cdots+22=253$，故负值集合的和为一百六十一，$S_D=-69$。因此 $h_K=69/23=3$。

这条有限公式不能单凭近似数值 L 值替代：所有整数特征值都可由有限次同余精确确定，右边给出确切的类数整数。对实二次域，特征标为偶函数，正弦加权和恰会消失，下一章将改用对数正弦公式，并把所得有限积识别为一个数域单位。

## 习题

<div data-mb-exercise="ch77-ex01">

设模十二的非平凡原始二次特征标 $\chi=\chi_3\chi_4$，其中 $\chi_3,\chi_4$ 是模三与模四的非平凡二次特征标。选取 $k=2$ 与 $k=3$，分别找出定理 (77.3) 中的单位 $c$，直接证明 $T_\chi(k)=0$。

</div>

<div data-mb-exercise="ch77-ex02">

对于 $D=-24$，使用模二十四的单位类和 Kronecker 符号列出正负值集合，计算有限类数和与类数。

</div>

<div data-mb-exercise="ch77-ex03">

对于 $D=-31$，从模三十一非零平方集合计算类数。说明为什么对应的原始二次特征标等于模三十一 Legendre 符号。

</div>

<div data-mb-exercise="ch77-ex04">

对任一模 $q$ 的非平凡偶特征标，证明 $\sum_{a=1}^{q-1}a\chi(a)=0$，并说明为什么虚二次域公式不适用于偶特征标。

</div>

<div data-mb-exercise="ch77-ex05">

设虚二次判别式 $D<-4$。利用 (77.9) 证明 $q=|D|$ 整除有限整数和 $S_D$，且 $S_D\ne0$；解释例外判别式负三、负四为何不能直接使用同样的整除结论。

</div>
