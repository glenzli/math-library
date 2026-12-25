# 第九十一章　Bergman 度量的曲率：球与多圆盘的对照

球和多圆盘都有显式 Bergman 核，因此能够精确计算度量本身。但度量的正定性只描述每个切空间的长度，还没有测量这个长度结构怎样随位置变化。Kähler 曲率研究的正是这种变化：沿两个复方向比较度量的二阶变化，并消除坐标的人工影响。两个域在 Bergman 度量下有相同的 Einstein 归一化，却有不同的全纯截面曲率。这个例子也解释了为什么仅了解 Ricci 张量的迹信息不足以决定整个曲率。

## 91.1　Kähler 曲率的符号与归一化

用坐标指标 $g_{k\bar l}=\partial_{z_k}\partial_{\bar z_l}\Phi$ 写 Kähler 度量（它与第十三章矩阵的下标排列互为转置，平方长度仍为 $\sum_{k,l}g_{k\bar l}v_k\bar v_l$）。记逆矩阵的指标为 $g^{p\bar q}$，即满足 $\sum_q g^{p\bar q}g_{k\bar q}=\delta^p_k$。采用曲率约定
$$
 R_{i\bar j k\bar l}=-\partial_i\partial_{\bar j}g_{k\bar l}
          +\sum_{p,q}g^{p\bar q}
                    (\partial_i g_{k\bar q})(\partial_{\bar j}g_{p\bar l}).
\tag{91.1}
$$
该公式来自切丛的 Chern 连接。在全纯坐标中，连接系数由度量相容性给出 $\Gamma^p_{ik}=\sum_q g^{p\bar q}\partial_i g_{k\bar q}$，取 $-\partial_{\bar j}\Gamma^p_{ik}$ 并以 $g_{p\bar l}$ 降指标，利用逆矩阵求导即得 (91.1)。Kähler 情形 $\partial_i g_{k\bar q}=\partial_k g_{i\bar q}$，因此该连接无挠。曲率由连接定义成为张量，所以坐标变换不改变其几何收缩。以下计算始终用这个复指标约定，不另乘实截面曲率习惯中可能出现的常数。

定义全纯截面曲率为
$$
       H_z(v)=\frac{\sum_{i,j,k,l}R_{i\bar j k\bar l}
                            v_i\bar v_j v_k\bar v_l}
                         {(\sum_{k,l} g_{k\bar l}v_k\bar v_l)^2},
                   \qquad v\ne0.
\tag{91.2}
$$
Ricci 张量是另一个收缩：
$$
             \operatorname{Ric}_{i\bar j}
                  =\sum_{k,l}g^{k\bar l}R_{i\bar j k\bar l}
                  =-\partial_i\partial_{\bar j}\log\det(g).
\tag{91.3}
$$
第二式可通过对 (91.1) 取迹验证：矩阵恒等式 $d\log\det G=\operatorname{tr}(G^{-1}dG)$ 和 $d G^{-1}=-G^{-1}(dG)G^{-1}$ 的两项分别产生二阶导及一阶导乘积。若 $\operatorname{Ric}=\lambda g$（常数 $\lambda$），称为 Kähler–Einstein 度量。

若一点处所有一阶导 $\partial_i g_{k\bar l}$ 为零，则 (91.1) 只剩第一项；这种情形由第六十四章的 Kähler 正规坐标保证可做到。对于下面的两个模型，原点处的标准坐标就已使一阶导消失，且两个域各自的自同构可把任意点送到原点；第十三章证明它们保持 Bergman 度量，所以只需计算原点。

## 91.2　单位球的常负全纯截面曲率

令 $t=\|z\|^2$，忽略核中的正乘法常数，球的 Bergman 势为
$$
                  \Phi(z)=-(n+1)\log(1-t)
                   =(n+1)(t+t^2/2+O(\|z\|^6)).
$$
这里余项是由对数幂级数给出的解析余项。于是 $g_{k\bar l}(0)=(n+1)\delta_{kl}$，一阶导为零。取四阶混合导，只有 $t^2/2$ 贡献：
$$
  \left.\partial_i\partial_{\bar j}\partial_k\partial_{\bar l}
                      \frac{t^2}{2}\right|_{z=0}
             =\delta_{ij}\delta_{kl}+\delta_{il}\delta_{kj}.
$$
利用 (91.1)，得到
$$
      R_{i\bar j k\bar l}(0)=-(n+1)
                       (\delta_{ij}\delta_{kl}+\delta_{il}\delta_{kj}).
\tag{91.4}
$$
任取 $v\ne0$，曲率分子为 $-2(n+1)\|v\|^4$，分母为 $(n+1)^2\|v\|^4$。因此
$$
                    H_z(v)=-\frac2{n+1}
\tag{91.5}
$$
对任意点和任意非零方向成立。

另由 (91.3) 及第十三章 $\det(g)=\mathrm{const}\cdot K_D(z,z)$，取对数差为常数，故 $\operatorname{Ric}_{i\bar j}=-g_{i\bar j}$。或者在原点用 (91.4) 收缩，$\sum_{k,l}g^{k\bar l}(0)R_{i\bar j k\bar l}(0)=-(n+1)\delta_{ij}$，再以等距自同构传遍全域。

## 91.3　多圆盘也 Einstein，但曲率依赖方向

多圆盘的 Bergman 势为 $\Phi=-2\sum_{\alpha=1}^n\log(1-|z_\alpha|^2)$ 加常数。在原点展开
$$
              \Phi=2\sum_\alpha |z_\alpha|^2+
                           \sum_\alpha |z_\alpha|^4+O(\|z\|^6).
$$
$g_{k\bar l}(0)=2\delta_{kl}$，一阶导同样为零。四阶混合导只有 $i=j=k=l$ 时非零，值为 $4$；故 $R_{i\bar j k\bar l}(0)=-4$ 当所有指标相同，其他为零。于是
$$
       H_0(v)=-\frac{\sum_{\alpha=1}^n|v_\alpha|^4}
                         {(\sum_{\alpha=1}^n|v_\alpha|^2)^2}.
\tag{91.6}
$$
写 $a_\alpha=|v_\alpha|^2\ge0$，则 $\sum a_\alpha^2\le(\sum a_\alpha)^2\le n\sum a_\alpha^2$，故曲率在 $[-1,-1/n]$ 内。沿坐标轴达 $-1$，沿所有坐标模长相等的非零方向达 $-1/n$。任意点可用逐圆盘自同构送到零点，故每个切空间上的取值范围相同。

第十三章对多圆盘同样得到 $\det(g)=\mathrm{const}\cdot K_D(z,z)$，故其 Ricci 张量也为 $-g$。但当 $n\ge2$ 时，多圆盘全纯截面曲率不是常数，球却是常数。这给出另一个双全纯不等价的曲率证明，而无须使用两域 Ricci 张量的任何差别。

## 习题

<div data-mb-exercise="ch91-ex01">

**练习 91.1。** 在 $\Delta$ 上不局限于原点，直接用 $g(z)=2/(1-|z|^2)^2$ 和 (91.1)–(91.3) 计算全纯截面曲率及 Ricci 张量。

</div>

<div data-mb-exercise="ch91-ex02">

**练习 91.2。** 在球的原点，用 (91.4) 分别计算单位坐标向量方向的全纯截面曲率以及两个互相不同坐标方向间的归一化双截面曲率 $R_{i\bar i k\bar k}/(g_{i\bar i}g_{k\bar k})$（$i\ne k$）。

</div>

<div data-mb-exercise="ch91-ex03">

**练习 91.3。** 在 $\Delta^n$ 的原点，若向量 $v$ 恰有 $m$ 个非零坐标，且这些坐标的模长相同，求其全纯截面曲率。

</div>

<div data-mb-exercise="ch91-ex04">

**练习 91.4。** 将任意 Kähler 度量 $g$ 乘正常数 $a$，用 (91.1)–(91.3) 推出新的曲率张量、全纯截面曲率和 Ricci 张量的变化规则。若原度量 Einstein，新的 Einstein 常数是多少？

</div>

<div data-mb-exercise="ch91-ex05">

**练习 91.5。** 对 $D=\mathbb B^p\times\mathbb B^q$（$p,q\ge1$），利用积域核公式和 (91.5) 计算原点方向 $(v,w)$ 的全纯截面曲率。以单位方向说明其 Ricci 张量虽为 $-g$，但全纯截面曲率不是常数。

</div>

[本章习题解答](SOLUTIONS.md#第九十一章)
