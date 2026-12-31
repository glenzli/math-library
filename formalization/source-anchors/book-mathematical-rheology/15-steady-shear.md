# #h-7731bcac50401aaa Oldroyd–B 剪切稳态的应力和能量账

习题 #h-6b3735d2d61c201f（稳态应力）。 取 $\tau g=2$，写出剪切稳态矩阵、行列式、聚合物剪切应力及第一法向应力差。

解答 #h-123f7360f1400096（对应 @h-6b3735d2d61c201f）。$s=2$ 给 $A_\infty=\bigl(\begin{smallmatrix}9&2\\2&1\end{smallmatrix}\bigr)$，行列式为 $9-4=5$。剪切应力为 $2\eta_{\mathrm p}/\tau$，第一法向应力差为 $(9-1)\eta_{\mathrm p}/\tau=8\eta_{\mathrm p}/\tau$。非零法向差与剪切黏度为常数并不矛盾。

习题 #h-2091c9b80e4a36ff（稳态功率平衡）。 对 $\tau g=2$ 的剪切稳态，用矩阵的逆直接核对上一章能量账中的输入功与耗散相等。

解答 #h-a2b718fbbd302af7（对应 @h-2091c9b80e4a36ff）。逆矩阵为 $\frac15\bigl(\begin{smallmatrix}1&-2\\-2&9\end{smallmatrix}\bigr)$，所以 $\operatorname{tr}(A+A^{-1}-2I)=10+2-4=8$，耗散为 $4\eta_{\mathrm p}/\tau^2$。由 $D_{12}=D_{21}=g/2$，输入功为 $\sigma_{\mathrm p}:D=\eta_{\mathrm p}g^2=4\eta_{\mathrm p}/\tau^2$，恰抵消，符合稳态自由能不变。
