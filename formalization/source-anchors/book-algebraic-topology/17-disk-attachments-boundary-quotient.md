# #h-9d6a097f62bb45e5 圆盘附着与边界商

命题 #h-ff25d147b280f8d3（圆盘附着空间）：设 $Y$ 为 Hausdorff 空间，$\varphi_\lambda:S^{n-1}\to Y$ 为一族连续附着映射。构造

$$
Y\cup_\varphi\coprod_\lambda D_\lambda^n
=\Big(Y\amalg\coprod_\lambda D_\lambda^n\Big)/\big(x\sim\varphi_\lambda(x),\ x\in S^{n-1}_\lambda\big).
$$

式中的圆盘是闭单位球，取欧氏拓扑，$D^0$ 为单点，$S^{-1}=\varnothing$。圆盘到商空间的映射称为**特征映射**，其内部像称为开放 $n$ 维胞腔。由于识别只作用在边界与 $Y$，圆盘内部的限制是到胞腔的同胚。具体地，圆盘内部的一切开子集在不交并中仍开且饱和，因此它们的商像开。$Y$ 的像是闭子集，且包含是嵌入。为验证嵌入，对 $Y$ 的开子集 $O$，每个 $\varphi_\lambda^{-1}(O)$ 在 $S^{n-1}$ 中开，可选圆盘开集 $O_\lambda$ 使 $O_\lambda\cap S^{n-1}=\varphi_\lambda^{-1}(O)$。$O$ 与这些 $O_\lambda$ 的并开且饱和，所以商空间中有开集与 $Y$ 的交为 $O$。

习题 #h-546c966be1ae30b6（圆盘边界商与球面）：证明将 $D^n$ 的整个边界粘为一点得到 $S^n$，其中 $n\ge 1$。可将 $D^n$ 的内部先同胚到 $\mathbb R^n$，再用立体投影补上无穷远点。

解答 #h-319168f5d4bc30bd（对应 @h-546c966be1ae30b6）：在圆盘内部用 $u=x/(1-\|x\|)$，其逆为 $x=u/(1+\|u\|)$。令立体投影的逆为

$$
u\longmapsto \frac{(2u,\|u\|^2-1)}{1+\|u\|^2}\in S^n.
$$

当 $\|x\|\to1$，有 $\|u\|\to\infty$，像的前 $n$ 个坐标趋于零，末坐标趋于 $1$，且这一结论与方向无关。故可在全部边界点取北极，以连续方式延拓。所得映射经商给出 $D^n/S^{n-1}\to S^n$ 的连续双射。定义域紧且值域 Hausdorff，故为同胚。
