# #h-c1eaad18282c3c03 两侧管的体积公式

定理 #h-79d2510927888b43（两侧管的体积公式）：## 36.2 每个主曲率方向给出一个一次伸缩量

以下采用 $S_x=d\nu_x:T_xM\to T_xM$ 的符号约定，所以外向单位法向下，半径 $R$ 的球面主曲率是 $1/R$。$S_x$ 对称：在局部坐标里对 $\langle\nu,\partial_i x\rangle=0$ 求导，利用二阶混合偏导相等，就得到 $\langle d\nu(\partial_j x),\partial_i x\rangle$ 对 $i,j$ 对称。记其特征值为 $\kappa_1,\ldots,\kappa_m$。

取 $\varepsilon$ 小于命题 36.1 的半径，可以进一步缩小它以保证各 $1+t\kappa_i>0$。设 $\sigma_j(\kappa)$ 是主曲率的第 $j$ 个基本对称多项式、$\sigma_0=1$，则

$$
|U_\varepsilon(M)|
=\sum_{\substack{0\le j\le m\\j\ {\rm even}}}
\frac{2\varepsilon^{j+1}}{j+1}\int_M \sigma_j(\kappa)\,dA.
\tag{36.1}
$$

**证明。** 法坐标沿切向 $v$ 的导数是 $(I+tS_x)v$，沿 $t$ 的导数是单位法向。取一组正交单位主方向后，切向体积的伸缩率就是 $\prod_i(1+t\kappa_i)$，而法向因子为一。由于 $\Phi$ 已单射，换元得到

$$
|U_\varepsilon(M)|=\int_M\int_{-\varepsilon}^{\varepsilon}
\prod_{i=1}^m(1+t\kappa_i)\,dt\,dA.
$$

多项式的奇次项在对称积分里为零，偶次项逐一积分，正是 (36.1)。
