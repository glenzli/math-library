# #h-0ff0726256fe008e 两个零测投影的乘积与 Lipschitz 曲线

习题 #h-100164734c50b955（两个零测投影的乘积与 Lipschitz 曲线）：若 $A,B\subset\mathbb R$ 都是 Lebesgue 零测集，用长度公式说明 $A\times B$ 与每一条 Lipschitz 曲线的交集都具有零长度。这个结论需要 $A,B$ 自相似吗？

解答 #h-9db8230bc86dceee（对应 @h-100164734c50b955）：对 Lipschitz 曲线 $\gamma$，令 $E=\gamma^{-1}(A\times B)$，逐坐标在 $E$ 上用面积公式，两个积分都为零。若 $A,B$ 未指定 Borel 性，可先用包含它们的 Borel 零测集代替，让参数原像可测。于是可测原像上的两个坐标导数都几乎处处为零，再用向量值面积公式得到交集的长度为零。用到的只是两个投影长度都为零，并没有使用自相似。
